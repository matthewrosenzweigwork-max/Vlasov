module
public import KineticRiesz.Impl.LaneA.LocalUniq
public import KineticRiesz.Pro.JetRegular
public import KineticRiesz.Impl.LaneD.LocalLimitSmooth

/-! The derivative bounds in the averaging argument require mixed derivatives.
Retain the time classes in the proof of LaneD.LocalLimit.contDiffOn_of_transport
(the induction below is extracted from LocalLimitSmooth), apply TD.field, and
use a time-dependent composition rule to bootstrap the characteristics. -/
set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH.Packet
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ContDiff
variable {d : ℕ}

open KineticRiesz.LaneA.LocalFlow KineticRiesz.LaneA.LocalUniq
open KineticRiesz.Impl.LaneD.LocalLimit KineticRiesz.Impl.LaneD.JointCont
variable {s κ T U : ℝ} {g : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d}

theorem transport_differentiation {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {a b : ℝ}
    (hab : a < b) (κ : ℝ) {f : ℝ → Phase d → ℝ} (hJ : IsJC f) (hG : Gr (univ : Set ℝ) f)
    (hD : Dt a b f (fun t z =>
      -(fderiv ℝ (f t) z (z.2, κ • rieszFieldSmooth s (f t) z.1)))) :
    ∀ n, TD a b (univ : Set ℝ) n f := by
  let Bl : (Phase d →L[ℝ] ℝ) →L[ℝ] Phase d →L[ℝ] ℝ := ContinuousLinearMap.id ℝ _
  let L₁ : Phase d →L[ℝ] Phase d :=
    (ContinuousLinearMap.inl ℝ (Pos d) (Pos d)).comp (ContinuousLinearMap.snd ℝ (Pos d) (Pos d))
  let L₂ : Pos d →L[ℝ] Phase d := κ • ContinuousLinearMap.inr ℝ (Pos d) (Pos d)
  let π : Phase d →L[ℝ] Pos d := ContinuousLinearMap.fst ℝ (Pos d) (Pos d)
  have hmain : ∀ n, TD a b (univ : Set ℝ) n f := by
    intro n
    induction n with
    | zero => exact ⟨hJ, hG⟩
    | succ n ih =>
      have hDf := TD.fderiv ih
      have hE := TD.field hs hab.le n ih
      have hEπ := TD.comp_clm_right π (fun z => norm_fst_le z)
        (fun m hm => by rw [mem_singleton_iff] at hm; rw [hm]) hE
      have hV : TD a b ({1} : Set ℝ) n (fun t z => L₁ z + L₂ (rieszFieldSmooth s (f t) (π z))) :=
        TD.add (TD.const L₁.contDiff (Gr.clm L₁))
          ((hEπ.weaken (M' := ({1} : Set ℝ)) fun m' hm' =>
            ⟨0, mem_singleton 0, by rw [mem_singleton_iff] at hm'; rw [hm']; norm_num⟩).clm_left L₂)
      have hB := TD.bilinear Bl (M₁ := (univ : Set ℝ)) (M₂ := ({1} : Set ℝ)) (M := univ)
        (fun m _ => ⟨m - 1, mem_univ _, 1, rfl, by linarith⟩) hDf hV
      have hψ := hB.clm_left (-ContinuousLinearMap.id ℝ ℝ)
      have e : (fun t z => (-ContinuousLinearMap.id ℝ ℝ)
          (Bl (fderiv ℝ (f t) z) (L₁ z + L₂ (rieszFieldSmooth s (f t) (π z))))) =
          fun t z => -(fderiv ℝ (f t) z (z.2, κ • rieszFieldSmooth s (f t) z.1)) := by
        funext t z
        have hz : L₁ z + L₂ (rieszFieldSmooth s (f t) (π z)) =
            (z.2, κ • rieszFieldSmooth s (f t) z.1) := by
          refine Prod.ext ?_ ?_ <;> simp [L₁, L₂, π]
        rw [hz]
        rfl
      rw [e] at hψ
      exact ⟨hJ, hG, _, hD, hψ⟩
  exact hmain

theorem field_time_class (hs : 0 < s ∧ s < d) (hT : 0 < T)
    (hf : IsSmoothRieszSol s κ g 0 T f) :
    ∃ E : ℝ → Pos d → Pos d, (∀ t ∈ Icc 0 T, E t = rieszFieldSmooth s (f t)) ∧
      ∀ n, TD 0 T ∅ n E := by
  let φ : ℝ → Phase d → ℝ := fun t => f (projIcc 0 T hT.le t)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : φ t = f t := by
    simp [φ,projIcc_of_mem hT.le ht]
  have hf' : IsSmoothRieszSolExt s κ (fun _ _ => 0) g 0 T f := hf
  have hj : IsJC φ := ⟨fun t => sol_slices hf' (projIcc 0 T hT.le t), fun j =>
    (KineticRiesz.Impl.LaneD.TimeCont.continuous_iteratedFDeriv_slice hT hf'.smooth j).comp
      (((show Continuous (projIcc 0 T hT.le) from continuous_projIcc).comp continuous_fst).prodMk continuous_snd)⟩
  have hg : Gr univ φ := by
    apply gr_of_decay
    intro k L
    obtain ⟨C,hC⟩ := sol_dec hf' k L
    exact ⟨C, fun t => hC (projIcc 0 T hT.le t)⟩
  have hD : Dt 0 T φ (fun t z =>
      -(fderiv ℝ (φ t) z (z.2, κ • rieszFieldSmooth s (φ t) z.1))) := by
    intro t ht z
    have h := hf'.equation t ht z
    simp only [add_zero] at h
    simp only [he t ht]
    exact h.congr (fun u hu => by rw [he u hu]) (by rw [he t ht])
  refine ⟨fun t => rieszFieldSmooth s (φ t), fun t ht => congrArg (rieszFieldSmooth s) (he t ht), fun n => ?_⟩
  exact (TD.field (Or.inl hs) hT.le n
    (transport_differentiation (Or.inl hs) hT κ hj hg hD n)).weaken
    (fun m hm => absurd hm (notMem_empty m))

#print axioms field_time_class
end KineticRiesz.Impl.LaneH.Packet
