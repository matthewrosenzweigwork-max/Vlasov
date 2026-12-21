module

public import KineticRiesz.Impl.LaneH.GavgPush
public import KineticRiesz.Impl.LaneE.SingIBP
public import KineticRiesz.Impl.LaneE.N6TopOne

/-!
# X7g node GP.3, step (c2): the field in initial coordinates (source l.8776-8781)

Along a smooth solution on `[0,b]` with characteristic flow `Φ = (X, V)` (κ = 1) and compactly supported
`f₀`, for `0 < s`, `s + 1 < d` (the X7g range `s ≤ d - 2`):
`E_u(x) = ∫ K_s(x - X_u(z)) f₀(z) dz`, the field written "in initial coordinates" (l.8783), with
`E_u = rieszFieldSmooth s (f u) = K_s ⋆ ρ_u` (E's `SingIBP.rieszFieldSmooth_eq_integral`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory

variable {d : ℕ}

/-- **GP.3c2 (the field along the flow).** -/
theorem field_lagrange {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < d)
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) (hc₀ : HasCompactSupport f₀) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) b) (x : Pos d) :
    rieszFieldSmooth s (f u) x = ∫ z, f₀ z • rieszForce s (x - (Φ u z).1) := by
  have hd : 1 ≤ d := LaneE.SingIBP.one_le_d_of hs0.le hsd
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hf' : IsSmoothRieszSolExt s 1 (fun _ _ => 0) f₀ 0 b f := hf
  obtain ⟨Y, Yi, hYc, hYic, hinv, hconst, hΦY, hmp⟩ := LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hsl := LaneD.SpatialDecay.contDiff_slice hu hf'.smooth
  -- support of `f u`
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ p ∈ Icc (0 : ℝ) b ×ˢ tsupport f₀, ‖Y p.1 p.2‖ ≤ R :=
    (isCompact_Icc.prod hc₀).exists_bound_of_continuousOn hYc.continuousOn
  have hRu : ∀ w, f u w ≠ 0 → ‖w‖ ≤ max R 0 := fun w hw => by
    have hYw : Y u (Yi u w) = w := (hinv u).2 w
    have hz : f₀ (Yi u w) ≠ 0 := by rwa [← hconst u hu, hYw]
    have := hR (u, Yi u w) ⟨hu, subset_tsupport _ hz⟩
    rw [hYw] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨hρ, hρc, -, -⟩ := LaneE.N6Top.rho_deriv_le 0 hsl hRu
    (LaneE.N6Top.le_supD 0 hsl (le_max_right _ _) hRu)
  have hρ1 : ContDiff ℝ 1 (spatialDensity (f u)) := by simpa using hρ
  rw [LaneE.SingIBP.rieszFieldSmooth_eq_integral hs0.le hsd hρ1 hρc x]
  -- reflect
  have hrefl : ∫ y, spatialDensity (f u) (x - y) • rieszForce s y =
      ∫ y, spatialDensity (f u) y • rieszForce s (x - y) := by
    have := integral_sub_left_eq_self (fun y => spatialDensity (f u) y • rieszForce s (x - y))
      (volume : Measure (Pos d)) x
    simpa only [sub_sub_cancel] using this
  rw [hrefl]
  -- unfold the density and use Fubini
  have hfc : Continuous (f u) := hsl.continuous
  have hfm : Measurable (rieszForce (d := d) s) := by
    unfold rieszForce
    exact ((measurable_norm.pow_const _).inv).smul measurable_id
  set B : Set (Pos d) := Metric.closedBall 0 (max R 0) with hBdef
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ w, ‖f u w‖ ≤ A := by
    obtain ⟨A, hA⟩ := (LaneE.N6Top.hasCompactSupport_of_le hRu).exists_bound_of_continuous hfc
    exact ⟨A, hA⟩
  have hint : Integrable (fun w : Phase d => f u w • rieszForce s (x - w.1)) := by
    set F : Pos d → Pos d := (Metric.closedBall x (max R 0)).indicator (rieszForce s) with hFdef
    have hF : Integrable F :=
      ((LaneA.locallyIntegrable_rieszForce hd hs0.le hsd).integrableOn_isCompact
        (isCompact_closedBall x (max R 0))).integrable_indicator Metric.isClosed_closedBall.measurableSet
    have hg : Integrable (fun y : Pos d => A * ‖F (x - y)‖) := (hF.comp_sub_left x).norm.const_mul A
    have hh : Integrable (fun v : Pos d => B.indicator (fun _ => (1 : ℝ)) v) :=
      IntegrableOn.integrable_indicator (integrableOn_const
        (isCompact_closedBall (0 : Pos d) (max R 0)).measure_lt_top.ne) Metric.isClosed_closedBall.measurableSet
    have hprod : Integrable (fun w : Phase d =>
        (A * ‖F (x - w.1)‖) * B.indicator (fun _ => (1 : ℝ)) w.2) := by
      rw [Measure.volume_eq_prod]
      exact hg.mul_prod hh
    refine hprod.mono' ((hfc.aestronglyMeasurable).smul
      ((hfm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : f u w = 0
    · rw [hw, zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg ((norm_nonneg _).trans (hA 0)) (norm_nonneg _))
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    · have hwR := hRu w hw
      have h1 : w.1 ∈ B := by
        rw [hBdef, Metric.mem_closedBall, dist_zero_right]; exact (norm_fst_le w).trans hwR
      have h2 : w.2 ∈ B := by
        rw [hBdef, Metric.mem_closedBall, dist_zero_right]; exact (norm_snd_le w).trans hwR
      have h1' : x - w.1 ∈ Metric.closedBall x (max R 0) := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        rw [hBdef, Metric.mem_closedBall, dist_zero_right] at h1
        exact h1
      rw [hFdef, Set.indicator_of_mem h1', Set.indicator_of_mem h2, mul_one, norm_smul]
      exact mul_le_mul_of_nonneg_right (hA w) (norm_nonneg _)
  have hfub : ∫ y, spatialDensity (f u) y • rieszForce s (x - y) =
      ∫ w : Phase d, f u w • rieszForce s (x - w.1) := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [spatialDensity]
    exact (integral_smul_const _ _).symm
  rw [hfub]
  -- push forward by the flow
  have hYt : Continuous (Y u) := hYc.comp (continuous_const.prodMk continuous_id)
  have hYit : Continuous (Yi u) := hYic.comp (continuous_const.prodMk continuous_id)
  let e : Phase d ≃ₜ Phase d :=
    { toFun := Y u, invFun := Yi u, left_inv := (hinv u).1, right_inv := (hinv u).2,
      continuous_toFun := hYt, continuous_invFun := hYit }
  have hemb : MeasurableEmbedding (Y u) := e.measurableEmbedding
  rw [← (hmp u).integral_comp hemb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [hconst u hu, hΦY u hu]

end KineticRiesz.Impl.LaneD.X7g
