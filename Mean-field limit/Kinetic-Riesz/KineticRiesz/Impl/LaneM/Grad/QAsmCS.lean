module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# prop:gradient G8, node B1b: weighted Cauchy-Schwarz in `ℝ≥0∞`, product form

Author M (Lane M). Generic. `(∫ f g)² ≤ (∫ f²/ω)(∫ ω g²)` for measurable `f, g` and a measurable weight `0 < ω < ∞`.
Used for the `a`-integral of the shift terms: `|∫ α · T∘Ξ| ≤ ‖α‖_ℋ ‖T∘Ξ‖_{L²(ω)}`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneM.Grad.QAsmCS

open MeasureTheory
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S]

theorem lintegral_mul_sq_le_prod (μ : Measure S) {f g ω : S → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hω : Measurable ω) (hω0 : ∀ c, ω c ≠ 0) (hωt : ∀ c, ω c ≠ ⊤) :
    (∫⁻ c, f c * g c ∂μ) ^ 2 ≤ (∫⁻ c, f c ^ 2 / ω c ∂μ) * ∫⁻ c, ω c * g c ^ 2 ∂μ := by
  set f₁ : S → ℝ≥0∞ := fun c => (f c ^ 2 * (ω c)⁻¹) ^ (1 / 2 : ℝ) with hf₁
  set g₁ : S → ℝ≥0∞ := fun c => (ω c * g c ^ 2) ^ (1 / 2 : ℝ) with hg₁
  have hf₁m : Measurable f₁ := ((hf.pow_const 2).mul hω.inv).pow_const _
  have hg₁m : Measurable g₁ := (hω.mul (hg.pow_const 2)).pow_const _
  have hfg : ∀ c, (f₁ * g₁) c = f c * g c := fun c => by
    simp only [Pi.mul_apply, hf₁, hg₁]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 : f c ^ 2 * (ω c)⁻¹ * (ω c * g c ^ 2) = (f c * g c) ^ 2 := by
      calc f c ^ 2 * (ω c)⁻¹ * (ω c * g c ^ 2) = f c ^ 2 * g c ^ 2 * ((ω c)⁻¹ * ω c) := by ring
        _ = f c ^ 2 * g c ^ 2 := by rw [ENNReal.inv_mul_cancel (hω0 c) (hωt c), mul_one]
        _ = (f c * g c) ^ 2 := by ring
    rw [h1, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf₁m.aemeasurable
    hg₁m.aemeasurable
  have e1 : ∫⁻ c, (f₁ * g₁) c ∂μ = ∫⁻ c, f c * g c ∂μ := lintegral_congr hfg
  have e2 : ∫⁻ c, f₁ c ^ (2 : ℝ) ∂μ = ∫⁻ c, f c ^ 2 / ω c ∂μ := lintegral_congr fun c => by
    simp only [hf₁, div_eq_mul_inv]
    rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∫⁻ c, g₁ c ^ (2 : ℝ) ∂μ = ∫⁻ c, ω c * g c ^ 2 ∂μ := lintegral_congr fun c => by
    simp only [hg₁]
    rw [← ENNReal.rpow_mul]; norm_num
  rw [e1, e2, e3] at hH
  calc (∫⁻ c, f c * g c ∂μ) ^ 2
      ≤ ((∫⁻ c, f c ^ 2 / ω c ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ c, ω c * g c ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' hH 2
    _ = (∫⁻ c, f c ^ 2 / ω c ∂μ) * ∫⁻ c, ω c * g c ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

end KineticRiesz.Impl.LaneM.Grad.QAsmCS
