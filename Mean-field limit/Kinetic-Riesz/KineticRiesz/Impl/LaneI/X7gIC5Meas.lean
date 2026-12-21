module

public import KineticRiesz.Impl.LaneI.X7gIC3Alg
public import KineticRiesz.Impl.LaneI.X7gIC3Bnd
public import KineticRiesz.Impl.LaneI.X7gIC3Slice
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# X7g IC.5a, slice and boundary identities for a bounded measurable phase density

The label density of IC.5a is not continuous (it carries an indicator), so the IC.3 slice identity and boundary form are
re-proved for a measurable phase function `h` that vanishes outside a ball and is bounded.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC5Meas

open Set MeasureTheory Metric KineticRiesz KineticRiesz.Impl.LaneI.X7gIC2 KineticRiesz.Impl.LaneI.X7gIC3
  KineticRiesz.Impl.LaneI.X7gIC3Alg KineticRiesz.Impl.LaneI.X7gIC3Slice

variable {d : ℕ}

theorem integrable_of_bdd {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [ProperSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {h : E → ℝ} (hm : Measurable h)
    {R C : ℝ} (hR : ∀ w, h w ≠ 0 → ‖w‖ ≤ R) (hC : ∀ w, |h w| ≤ C) : Integrable h μ := by
  have hb : Integrable ((closedBall (0 : E) R).indicator fun _ => C) μ :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  refine hb.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ closedBall (0 : E) R
  · rw [indicator_of_mem hw, Real.norm_eq_abs]
    exact hC w
  · rw [indicator_of_notMem hw]
    have h0 : h w = 0 := by
      by_contra hne
      exact hw (mem_closedBall_zero_iff.2 (hR w hne))
    simp [h0]

theorem integrable_mul_cont {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [ProperSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {h F : E → ℝ} (hm : Measurable h)
    {R C : ℝ} (hR : ∀ w, h w ≠ 0 → ‖w‖ ≤ R) (hC : ∀ w, |h w| ≤ C) (hF : Continuous F) :
    Integrable (fun w => h w * F w) μ := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hF.continuousOn
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine integrable_of_bdd (hm.mul hF.measurable) (R := R) (C := C * max K 0) ?_ ?_
  · intro w hw
    exact hR w (left_ne_zero_of_mul hw)
  · intro w
    by_cases hw : ‖w‖ ≤ R
    · rw [abs_mul]
      have h1 : |F w| ≤ max K 0 := by
        have := hK w (mem_closedBall_zero_iff.2 hw)
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      exact mul_le_mul (hC w) h1 (abs_nonneg _) hC0
    · have h0 : h w = 0 := by
        by_contra hne
        exact hw (hR w hne)
      simp [h0]
      exact mul_nonneg hC0 (le_max_right _ _)

theorem integrable_aug_meas {h : Pos d → ℝ} (hm : Measurable h) {R C : ℝ}
    (hR : ∀ v, h v ≠ 0 → ‖v‖ ≤ R) (hC : ∀ v, |h v| ≤ C) (i j : Fin (d + 1)) :
    Integrable (fun v => augVec v i * augVec v j * h v) := by
  have := integrable_mul_cont (μ := (volume : Measure (Pos d))) hm hR hC
    (F := fun v => augVec v i * augVec v j) ((continuous_augVec i).mul (continuous_augVec j))
  refine this.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only
  ring

theorem slice_label {h : Phase d → ℝ} (hm : Measurable h) {R C : ℝ} (hR : ∀ w, h w ≠ 0 → ‖w‖ ≤ R)
    (hC : ∀ w, |h w| ≤ C) {Ψ : ℝ × Pos d → Fin (d + 1) → ℝ}
    (hΨ : ∀ i, ContDiff ℝ 1 (fun p => Ψ p i)) (u : ℝ) :
    Integrable (fun x : Pos d => ∑ i, ∑ j, phaseMat (fun v => h (x, v)) i j *
        fderiv ℝ (fun q => Ψ q i) (u, x) (dirST j)) ∧
    ∫ x : Pos d, ∑ i, ∑ j, phaseMat (fun v => h (x, v)) i j *
        fderiv ℝ (fun q => Ψ q i) (u, x) (dirST j) = ∫ w, h w * lam Ψ u w := by
  have hΛc : Continuous (lam Ψ u) := by
    unfold lam
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_augVec i).comp continuous_snd).mul
      ((((hΨ i).continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_fst)).clm_apply
        (continuous_const.prodMk continuous_snd))
  have hint : Integrable (fun w : Phase d => h w * lam Ψ u w) :=
    integrable_mul_cont hm hR hC hΛc
  have hint' : Integrable (fun w : Pos d × Pos d => h w * lam Ψ u w) (volume.prod volume) := hint
  have hpt : ∀ x : Pos d, ∑ i, ∑ j, phaseMat (fun v => h (x, v)) i j *
      fderiv ℝ (fun q => Ψ q i) (u, x) (dirST j) = ∫ v, h (x, v) * lam Ψ u (x, v) := fun x => by
    have hslice : ∀ i j, Integrable (fun v : Pos d => augVec v i * augVec v j * h (x, v)) :=
      fun i j => integrable_aug_meas (hm.comp measurable_prodMk_left) (R := R) (C := C)
        (fun v hv => (norm_snd_le (x, v)).trans (hR _ hv)) (fun v => hC _) i j
    rw [sum_phaseMat hslice (fun i j => fderiv ℝ (fun q => Ψ q i) (u, x) (dirST j))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [lam]
    rw [sum_aug_aug (fun i => fderiv ℝ (fun q => Ψ q i) (u, x)) v]
  refine ⟨(hint'.integral_prod_left).congr (Filter.Eventually.of_forall fun x => (hpt x).symm), ?_⟩
  exact (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
    (integral_prod (fun w : Pos d × Pos d => h w * lam Ψ u w) hint').symm

theorem boundary_meas {h : Phase d → ℝ} (hm : Measurable h) {R C : ℝ} (hR : ∀ w, h w ≠ 0 → ‖w‖ ≤ R)
    (hC : ∀ w, |h w| ≤ C) {Ψu : Pos d → Fin (d + 1) → ℝ} (hΨu : ∀ i, Continuous fun x => Ψu x i) :
    ∫ w, h w * ∑ i, augVec w.2 i * Ψu w.1 i =
      ∫ x, ∑ i, phaseMat (fun v => h (x, v)) 0 i * Ψu x i := by
  have hcont : Continuous fun w : Phase d => ∑ i, augVec w.2 i * Ψu w.1 i :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_augVec i).comp continuous_snd).mul ((hΨu i).comp continuous_fst)
  have hint : Integrable (fun w : Pos d × Pos d => h w * ∑ i, augVec w.2 i * Ψu w.1 i)
      (volume.prod volume) := integrable_mul_cont hm hR hC hcont
  refine (integral_prod (fun w : Pos d × Pos d => h w * ∑ i, augVec w.2 i * Ψu w.1 i) hint).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hi : ∀ i, Integrable fun v : Pos d => augVec v 0 * augVec v i * h (x, v) := fun i =>
    integrable_aug_meas (hm.comp measurable_prodMk_left) (R := R) (C := C)
      (fun v hv => (norm_snd_le (x, v)).trans (hR _ hv)) (fun v => hC _) 0 i
  have e1 : ∀ i, phaseMat (fun v => h (x, v)) 0 i * Ψu x i =
      ∫ v, augVec v 0 * augVec v i * h (x, v) * Ψu x i := fun i => by
    rw [integral_mul_const]
    rfl
  simp_rw [e1]
  rw [← integral_finsetSum _ (fun i _ => (hi i).mul_const _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : augVec v 0 = 1 := by simp [augVec]
  rw [h0]
  ring

theorem density_int {h : Phase d → ℝ} (hm : Measurable h) {R C : ℝ} (hR : ∀ w, h w ≠ 0 → ‖w‖ ≤ R)
    (hC : ∀ w, |h w| ≤ C) {F : Pos d → ℝ} (hF : Continuous F) :
    ∫ x, spatialDensity h x * F x = ∫ w, h w * F w.1 := by
  have hint : Integrable (fun w : Pos d × Pos d => h w * F w.1) (volume.prod volume) :=
    integrable_mul_cont hm hR hC (hF.comp continuous_fst)
  have e := integral_prod (fun w : Pos d × Pos d => h w * F w.1) hint
  refine Eq.trans ?_ e.symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show spatialDensity h x * F x = ∫ v, h (x, v) * F x
  rw [integral_mul_const]
  rfl

end KineticRiesz.Impl.LaneI.X7gIC5Meas
