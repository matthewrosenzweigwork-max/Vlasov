module
public import KineticRiesz.Pro.ClassSchur
public import KineticRiesz.Impl.LaneB.LemStatsC
/-! TC-7 joint and both conditional square estimates for the projection. -/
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

variable {A B C M : ℝ≥0∞}
lemma lp_two_sq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {m : Measure α} {f : α → F} (hf : AEStronglyMeasurable f m) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂m = eLpNorm f 2 m ^ 2 := by
  symm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  convert ENNReal.rpow_inv_natCast_pow (show (2:ℕ) ≠ 0 by decide) (∫⁻ x, ‖f x‖ₑ ^ 2 ∂m) using 1 <;> norm_num [one_div]

lemma lp_two_of_sq {α : Type*} [MeasurableSpace α] {m : Measure α} {f : α → ℝ}
    (hf : Measurable f) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂m ≤ A^2) : eLpNorm f 2 m ≤ A := by
  rw [lp_two_sq hf.aestronglyMeasurable] at h
  exact ennreal_le_of_sq_le_sq h

lemma project_two (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hkx : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hky : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ A) :
    eLpNorm (Function.uncurry (project μ (act K L))) 2 (ν.prod ρ) ≤
      A * eLpNorm (Function.uncurry L) 2 (μ.prod ρ) := by
  have hm := project_meas μ (act_meas hK hL)
  apply lp_two_of_sq hm
  rw [mul_pow, ← lp_two_sq hL.aestronglyMeasurable,
    lintegral_prod_symm _ (hm.enorm.pow_const (2:ℕ)).aemeasurable,
    lintegral_prod_symm _ (hL.enorm.pow_const (2:ℕ)).aemeasurable,
    ← lintegral_const_mul _ (hL.enorm.pow_const (2:ℕ)).lintegral_prod_left]
  refine lintegral_mono fun z => ?_
  have hm' : Measurable (fun x => L x z) := hL.comp (measurable_id.prodMk measurable_const)
  exact schur_sq hK hm' hkx hky

lemma project_columns (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hkx : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hky : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ A) (z : E) :
    eLpNorm (fun y => project μ (act K L) y z) 2 ν ≤
      A * eLpNorm (fun x => L x z) 2 μ := by
  have hl : Measurable (fun x => L x z) := hL.comp (measurable_id.prodMk measurable_const)
  apply lp_two_of_sq ((project_meas μ (act_meas hK hL)).comp
    (show Measurable (fun y => (y,z)) from measurable_id.prodMk measurable_const))
  rw [mul_pow, ← lp_two_sq hl.aestronglyMeasurable]
  exact schur_sq hK hl hkx hky

lemma project_rows (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hky : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ A)
    (hl : ∀ᵐ x ∂μ, eLpNorm (L x) 2 ρ ≤ C) :
    ∀ᵐ y ∂ν, eLpNorm (project μ (act K L) y) 2 ρ ≤ A * C := by
  filter_upwards [hky] with y hy
  have hm : Measurable (fun x => K x y) := hK.comp (measurable_id.prodMk measurable_const)
  have hm' : Measurable (project μ (act K L) y) :=
    (project_meas μ (act_meas hK hL)).comp (measurable_const.prodMk measurable_id)
  apply lp_two_of_sq hm'
  let W := fun x z => ‖K x y‖ₑ * ‖L x z‖ₑ ^ 2
  have hw : Measurable (Function.uncurry W) :=
    (hm.comp measurable_fst).enorm.mul (hL.enorm.pow_const (2:ℕ))
  calc
    _ ≤ ∫⁻ z, A * ∫⁻ x, W x z ∂μ ∂ρ := by
      refine lintegral_mono fun z => ?_
      have h : Measurable (fun x => L x z) := hL.comp (measurable_id.prodMk measurable_const)
      exact (weighted_square μ hm h).trans (mul_le_mul_left hy _)
    _ = A * ∫⁻ x, ∫⁻ z, W x z ∂ρ ∂μ := by
      rw [lintegral_const_mul _ hw.lintegral_prod_left, lintegral_lintegral_swap hw.aemeasurable]
    _ ≤ A * ∫⁻ x, ‖K x y‖ₑ * C^2 ∂μ := by
      apply mul_le_mul_right
      refine lintegral_mono_ae ?_
      filter_upwards [hl] with x hx
      have h : Measurable (L x) := hL.comp (measurable_const.prodMk measurable_id)
      unfold W
      rw [lintegral_const_mul _ (h.enorm.pow_const (2:ℕ)),lp_two_sq h.aestronglyMeasurable]
      gcongr
    _ ≤ _ := by
      rw [lintegral_mul_const _ hm.enorm, mul_pow, sq A, mul_assoc]
      gcongr

#print axioms project_rows
#print axioms project_two
end KineticRiesz.Pro.Class.Triple
