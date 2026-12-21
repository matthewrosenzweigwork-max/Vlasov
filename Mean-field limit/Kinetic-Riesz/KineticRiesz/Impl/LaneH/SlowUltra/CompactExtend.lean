module
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointFamily
public import KineticRiesz.Impl.LaneA.LemLocal
public import KineticRiesz.Impl.LaneD.LocalContBasic
public import KineticRiesz.Impl.LaneA.LocalUniqRev
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneD.LocalCont
open scoped ContDiff
variable {d : ℕ}

/-- Restart the same compact classical solution at its actual right endpoint.
Uniqueness on a nontrivial overlapping interval is enough for exact gluing. -/
theorem compact_extend_fwd {s T : ℝ} (hs : 0 < s) (hsd : s < d) (hT : 0 < T)
    {f₀ : Phase d → ℝ} (hprob : IsProbDensity f₀) (hf0 : ContDiff ℝ ∞ f₀)
    (hc : HasCompactSupport f₀) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 T f) :
    ∃ T' > T, ∃ F, IsSmoothRieszSol s 1 f₀ 0 T' F ∧ (∀ t ∈ Icc 0 T, F t = f t) := by
  have hh : T ∈ Icc (0:ℝ) T := ⟨hT.le,le_rfl⟩
  have hfT := sol_slice_contDiff hf hh
  have hPT := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hprob hT le_rfl hT.le hf T hh
  obtain ⟨R,hR⟩ := (KineticRiesz.Impl.LaneA.lem_local s (Or.inl ⟨hs,hsd⟩) _ hprob
    (Or.inl ⟨hf0,hc⟩)).2.1 hc 1 0 T le_rfl hT.le f hf
  have hcT : HasCompactSupport (f T) :=
    (isCompact_closedBall (0 : Phase d) R).of_isClosed_subset isClosed_closure (hR T hh)
  obtain ⟨⟨τ,hτ,g,hg,_⟩,huniq⟩ :=
    (KineticRiesz.Impl.LaneA.lem_local s (Or.inl ⟨hs,hsd⟩) _ hPT (Or.inl ⟨hfT,hcT⟩)).1 1
  let m := min τ T
  have hm : 0 < m := lt_min hτ hT
  have hmτ : m ≤ τ := min_le_left _ _
  have hmT : m ≤ T := min_le_right _ _
  have hfs : IsSmoothRieszSol s 1 (f T) (-m) 0 (fun t => f (t+T)) := by
    have h' := sol_shift (-T) hf
    have h'' := sol_mono h' (a' := -m) (b' := 0) (by linarith) (by linarith)
    simpa [sub_neg_eq_add] using h''
  have hgs : IsSmoothRieszSol s 1 (f T) (-m) 0 g :=
    sol_mono hg (neg_le_neg hmτ) hτ.le
  have he := huniq (-m) 0 (by linarith) le_rfl _ _ hfs hgs
  have hk := sol_mono (sol_shift T hg) (a' := T-m) (b' := τ+T) (by linarith) le_rfl
  have hfk : ∀ t ∈ Icc (T-m) T, f t = g (t-T) := by
    intro t ht
    have h := he (t-T) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simpa using h
  let F := fun t => if t ≤ T then f t else g (t-T)
  have hF := sol_glue (F := F) hf hk (by linarith) hfk
    (fun t ht => ite_eq_left ht) (fun t ht => ite_eq_right (not_le.mpr ht))
  have hF0 : F 0 = f₀ := by dsimp [F]; rw [ite_eq_left hT.le,hf.initial]
  exact ⟨τ+T,by linarith,F,sol_change_data hF hF0,fun t ht => ite_eq_left ht.2⟩

end KineticRiesz.Impl.LaneH.SlowUltra
