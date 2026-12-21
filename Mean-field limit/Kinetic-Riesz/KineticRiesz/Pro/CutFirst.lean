module
public import KineticRiesz.Pro.CutSeparate
public import KineticRiesz.Impl.LaneE.TMaxRange
public import KineticRiesz.Impl.LaneE.X5sUncond
public import KineticRiesz.Impl.LaneE.X5aApprox

/-! Choice of a smooth invariant minorant before the angular exclusions. -/
set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneE.C4
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneF
open scoped ENNReal NNReal
variable {d q : ℕ}

theorem smooth_row {s : ℝ} (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2*q ≤ d)
    {f₀ : Phase d → ℝ} (hf : IsRotationAdmissible s q hq f₀)
    {T ε a : ℝ} (hT : 0 < T) (hε : 0 < ε) (ha : a < 1) :
    ∃ (F : Phase d → ℝ) (m b : ℝ) (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d),
      IsProbDensity F ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ HasCompactSupport F ∧
      (∀ α z, F (phaseRotation q hq α z) = F z) ∧
      0 < m ∧ a < m ∧ (∀ᵐ z, m * F z ≤ f₀ z) ∧
      0 < b ∧ IsSmoothRieszSol s 1 F 0 b f ∧ IsSmoothCharFlow s 1 f 0 b Φ ∧
      (ENNReal.ofReal T < rieszTMax s f₀ → b = T ∧ ∀ Ψ, IsRieszCharSol s f₀ T Ψ →
        ∀ t ∈ Icc (0:ℝ) T, ∀ z, ‖Ψ t z - Φ t z‖ ≤ ε) := by
  have hsd : s + 1 < d := by linarith
  have hsr := X5b.lemRange_of hs0 hsd
  obtain ⟨g,u,hgu⟩ := X5a.x5a_approx hq hf
  obtain ⟨-,hgf,-,-,-,hu,-,ha',-⟩ := id hgu
  let m := fun j => ∫ z, u j z
  let F := fun j z => u j z / m j
  have hprob := X5c.eventually_mu hf.1 hgf
    (u := u) (fun j => ⟨(hu j).1,(hu j).2.1⟩)
    (fun j => (hu j).2.2.2.1) (fun j => (hu j).2.2.2.2) ha'
  have hdata : ∀ᶠ j in atTop, IsProbDensity (F j) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F j) ∧ HasCompactSupport (F j) ∧
      (∀ α z, F j (phaseRotation q hq α z) = F j z) ∧
      0 < m j ∧ a < m j ∧ (∀ᵐ z, m j * F j z ≤ f₀ z) := by
    filter_upwards [hprob, ha'.eventually (lt_mem_nhds ha)] with j hj hm
    have hm0 : 0 < m j := lt_of_lt_of_le (by norm_num) hj.1
    refine ⟨hj.2.2.1,(hu j).1.div_const _,
      (hu j).2.1.comp_left (g := fun t : ℝ => t / m j) (zero_div _),
      fun α z => by simp only [F,(hu j).2.2.1],hm0,hm,?_⟩
    filter_upwards [hgf] with z hz
    unfold F
    rw [mul_div_cancel₀ _ hm0.ne',← hz]
    exact (hu j).2.2.2.2 z
  by_cases hl : ENNReal.ofReal T < rieszTMax s f₀
  · obtain ⟨Ψ,hΨ,huni⟩ := TMax.exists_unique_of_lt_rieszTMax hd s hs0 hs q hq f₀ hf T hl
    obtain ⟨R₀,Λ₀,P₀,hboot⟩ := X5c.x5c_boot hd hs0 hs hq hf g u hgu T Ψ hΨ
    have hlife := X5s.x5s_lifespan hd hs0 hs hq hf g u hgu T Ψ hΨ
    obtain ⟨j,⟨hp,hcd,hc,hi,hm,hm',hle⟩,hj,hb⟩ :=
      (hdata.and (hlife.and (hboot ε hε))).exists
    obtain ⟨f,Φ,hf',hΦ⟩ := smooth_from_life hs0 hsd hT hj
    have hΦ' := X5b.isRieszCharSol_of_smooth hs0 hsd hp.1 hc hT hf' hΦ
    obtain ⟨R,hR⟩ := X5b.sol_nonneg_and_support hsr hp.1 hc hT hf' hΦ
    have hL := X5b.lip_force_of hs0 hsd hT hf' hΦ hR
    refine ⟨F j,m j,T,f,Φ,hp,hcd,hc,hi,hm,hm',hle,hT,hf',hΦ,
      fun _ => ⟨rfl,fun Ψ' hΨ' t ht z => ?_⟩⟩
    rw [huni Ψ' hΨ' t ht]
    exact (hb T le_rfl Φ hΦ' hL).1 t ht z
  · obtain ⟨j,hp,hcd,hc,hi,hm,hm',hle⟩ := hdata.exists
    have htime : 0 < smoothLifespanFwd s 1 (F j) := by
      have hloc := (KineticRiesz.Impl.LaneA.lem_local s hsr (F j) hp (Or.inl ⟨hcd,hc⟩)).2.2.2 hc 1
      by_contra! h
      exact hloc.1 (lt_of_le_of_lt h ENNReal.zero_lt_top)
        ⟨0,0,fun b hb => (not_lt_of_ge (h.trans zero_le) hb).elim⟩
    obtain ⟨v,hv,hv'⟩ := exists_between htime
    have hne := (hv'.trans_le le_top).ne
    have hpv := ENNReal.toReal_pos hv.ne' hne
    obtain ⟨f,Φ,hf',hΦ⟩ := smooth_from_life (F := F j) hs0 hsd hpv
      (by rwa [ENNReal.ofReal_toReal hne])
    exact ⟨F j,m j,v.toReal,f,Φ,hp,hcd,hc,hi,hm,hm',hle,hpv,hf',hΦ,fun h => (hl h).elim⟩

#print axioms smooth_row
end KineticRiesz.Impl.LaneE.C4
