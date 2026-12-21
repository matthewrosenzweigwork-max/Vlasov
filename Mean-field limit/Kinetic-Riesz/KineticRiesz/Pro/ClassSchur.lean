module
public import KineticRiesz.Pro.ClassForceTrip
public import KineticRiesz.Impl.LaneC.LemFieldderLpGen
/-! Weighted square bounds for the projected two-label kernel. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {N : ℕ}
variable {μ ν ρ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
variable {F : E → E → E → ℝ} {p : ℝ}
variable {d : ℕ} {K : E → E → Pos d} {L : E → E → Pos d →L[ℝ] ℝ}

lemma weighted_square (μ : Measure E) [IsProbabilityMeasure μ] {k : E → Pos d}
    {l : E → Pos d →L[ℝ] ℝ} (hk : Measurable k) (hl : Measurable l) :
    ‖∫ x, l x (k x) ∂μ‖ₑ ^ 2 ≤
      (∫⁻ x, ‖k x‖ₑ ∂μ) * ∫⁻ x, ‖k x‖ₑ * ‖l x‖ₑ ^ 2 ∂μ := by
  have h := Impl.LaneC.LemFieldderAux.lintegral_rpow_le_mass_mul
    (μ := μ.withDensity (fun x => ‖k x‖ₑ)) hl.enorm.aemeasurable (show (1:ℝ) ≤ 2 by norm_num)
  rw [show (2:ℝ)-1 = 1 by norm_num, ENNReal.rpow_one,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,lintegral_withDensity_eq_lintegral_mul_non_measurable _ hk.enorm (ae_of_all _ fun _ => enorm_lt_top),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hk.enorm (ae_of_all _ fun _ => enorm_lt_top)] at h
  simp only [ENNReal.rpow_ofNat] at h
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) h
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => by
    rw [mul_comm]; exact ContinuousLinearMap.le_opENorm _ _)

lemma schur_sq {A : ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) {l : E → Pos d →L[ℝ] ℝ} (hl : Measurable l)
    (hkx : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hky : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ A) :
    ∫⁻ y, ‖∫ x, l x (K x y) ∂μ‖ₑ ^ 2 ∂ν ≤ A^2 * ∫⁻ x, ‖l x‖ₑ ^ 2 ∂μ := by
  let W := fun x y => ‖K x y‖ₑ * ‖l x‖ₑ ^ 2
  have hw : Measurable (Function.uncurry W) :=
    hK.enorm.mul ((hl.comp measurable_fst).enorm.pow_const (2:ℕ))
  calc
    _ ≤ ∫⁻ y, A * ∫⁻ x, W x y ∂μ ∂ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [hky] with y hy
      have hm : Measurable (fun x => K x y) := hK.comp (measurable_id.prodMk measurable_const)
      exact (weighted_square μ hm hl).trans (mul_le_mul_left hy _)
    _ = A * ∫⁻ x, ∫⁻ y, W x y ∂ν ∂μ := by
      rw [lintegral_const_mul _ hw.lintegral_prod_left, lintegral_lintegral_swap hw.aemeasurable]
    _ ≤ A * ∫⁻ x, A * ‖l x‖ₑ ^ 2 ∂μ := by
      apply mul_le_mul_right
      refine lintegral_mono_ae ?_
      filter_upwards [hkx] with x hx
      have hm : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
      unfold W
      rw [lintegral_mul_const _ hm.enorm]
      exact mul_le_mul_left hx _
    _ = _ := by rw [lintegral_const_mul _ (hl.enorm.pow_const (2:ℕ)),sq,mul_assoc]

#print axioms schur_sq
end KineticRiesz.Pro.Class.Triple
