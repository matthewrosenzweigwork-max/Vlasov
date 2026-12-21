module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# prop:gradient G8, node B1: the weighted Cauchy-Schwarz / Tonelli step behind `∫ |T|² ≤ ‖κ‖₁ · (image density) · ∫ |D|²/ω`

Author M (Lane M). Generic, carrier-free, in `ℝ≥0∞`. For a jointly measurable kernel `G : Y → S → ℝ≥0∞`, a measurable
amplitude `a` and a measurable weight `0 < w < ∞`:
* `lintegral_mul_sq_le`: `(∫ a G)² ≤ (∫ a²/w · G) · (∫ w · G)` (Cauchy-Schwarz with the weight split);
* `lintegral_sq_kernel_le`: if `∫ w · G y ≤ B` for every `y` then
  `∫_y (∫_c a(c) G(y, c) dc)² dy ≤ B · ∫_c a(c)²/w(c) · (∫_y G(y, c) dy) dc` (Tonelli).
In G8 `G y c = ‖κ(y - X c)‖ₑ`, `a = ‖D‖ₑ`, `w = ω_t²`: `∫_y G(y, c) dy = ‖κ‖₁` for every `c` and the image-density bound
supplies `B`. This replaces Young's inequality (not in Mathlib) and the source's `p̃, R` decomposition.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneM.Grad.QAsmYoung

open MeasureTheory
open scoped ENNReal

variable {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]

/-- Weighted Cauchy-Schwarz in `ℝ≥0∞`: `(∫ a G)² ≤ (∫ a²/w · G)(∫ w · G)`. -/
theorem lintegral_mul_sq_le (μ : Measure S) {a G w : S → ℝ≥0∞} (ha : Measurable a)
    (hG : Measurable G) (hw : Measurable w) (hw0 : ∀ c, w c ≠ 0) (hwt : ∀ c, w c ≠ ⊤) :
    (∫⁻ c, a c * G c ∂μ) ^ 2 ≤ (∫⁻ c, a c ^ 2 / w c * G c ∂μ) * ∫⁻ c, w c * G c ∂μ := by
  set f : S → ℝ≥0∞ := fun c => (a c ^ 2 * (w c)⁻¹ * G c) ^ (1 / 2 : ℝ) with hf
  set g : S → ℝ≥0∞ := fun c => (w c * G c) ^ (1 / 2 : ℝ) with hg
  have hfm : Measurable f := (((ha.pow_const 2).mul hw.inv).mul hG).pow_const _
  have hgm : Measurable g := (hw.mul hG).pow_const _
  have hfg : ∀ c, (f * g) c = a c * G c := fun c => by
    simp only [Pi.mul_apply, hf, hg]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 : a c ^ 2 * (w c)⁻¹ * G c * (w c * G c) = (a c * G c) ^ 2 := by
      calc a c ^ 2 * (w c)⁻¹ * G c * (w c * G c) = a c ^ 2 * G c * G c * ((w c)⁻¹ * w c) := by ring
        _ = a c ^ 2 * G c * G c := by rw [ENNReal.inv_mul_cancel (hw0 c) (hwt c), mul_one]
        _ = (a c * G c) ^ 2 := by ring
    rw [h1, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hfm.aemeasurable
    hgm.aemeasurable
  have e1 : ∫⁻ c, (f * g) c ∂μ = ∫⁻ c, a c * G c ∂μ := lintegral_congr hfg
  have e2 : ∫⁻ c, f c ^ (2 : ℝ) ∂μ = ∫⁻ c, a c ^ 2 / w c * G c ∂μ := lintegral_congr fun c => by
    simp only [hf, div_eq_mul_inv]
    rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∫⁻ c, g c ^ (2 : ℝ) ∂μ = ∫⁻ c, w c * G c ∂μ := lintegral_congr fun c => by
    simp only [hg]
    rw [← ENNReal.rpow_mul]; norm_num
  rw [e1, e2, e3] at hH
  calc (∫⁻ c, a c * G c ∂μ) ^ 2
      ≤ ((∫⁻ c, a c ^ 2 / w c * G c ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ c, w c * G c ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' hH 2
    _ = (∫⁻ c, a c ^ 2 / w c * G c ∂μ) * ∫⁻ c, w c * G c ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- The kernel form: `∫_y (∫_c a G)² ≤ B ∫_c a²/w (∫_y G)`, given `∫ w G(y, ·) ≤ B` for every `y`. -/
theorem lintegral_sq_kernel_le (μ : Measure S) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {G : Y → S → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) {a w : S → ℝ≥0∞}
    (ha : Measurable a) (hw : Measurable w) (hw0 : ∀ c, w c ≠ 0) (hwt : ∀ c, w c ≠ ⊤) {B : ℝ≥0∞}
    (hB : ∀ y, ∫⁻ c, w c * G y c ∂μ ≤ B) :
    ∫⁻ y, (∫⁻ c, a c * G y c ∂μ) ^ 2 ∂ν ≤ B * ∫⁻ c, a c ^ 2 / w c * ∫⁻ y, G y c ∂ν ∂μ := by
  have hGy : ∀ y, Measurable (G y) := fun y => hG.comp measurable_prodMk_left
  have hGc : ∀ c, Measurable fun y => G y c := fun c => hG.comp measurable_prodMk_right
  have hmeas : Measurable (Function.uncurry fun (y : Y) (c : S) => a c ^ 2 / w c * G y c) := by
    have : Function.uncurry (fun (y : Y) (c : S) => a c ^ 2 / w c * G y c) =
        fun p : Y × S => (a p.2 ^ 2 * (w p.2)⁻¹) * Function.uncurry G p := by
      funext p; simp [Function.uncurry, div_eq_mul_inv]
    rw [this]
    exact (((ha.pow_const 2).comp measurable_snd).mul (hw.inv.comp measurable_snd)).mul hG
  have hswap : ∫⁻ y, ∫⁻ c, a c ^ 2 / w c * G y c ∂μ ∂ν =
      ∫⁻ c, ∫⁻ y, a c ^ 2 / w c * G y c ∂ν ∂μ :=
    (lintegral_lintegral_swap (f := fun (c : S) (y : Y) => a c ^ 2 / w c * G y c)
      (hmeas.comp measurable_swap).aemeasurable).symm
  calc ∫⁻ y, (∫⁻ c, a c * G y c ∂μ) ^ 2 ∂ν
      ≤ ∫⁻ y, (∫⁻ c, a c ^ 2 / w c * G y c ∂μ) * B ∂ν := lintegral_mono fun y =>
        (lintegral_mul_sq_le μ ha (hGy y) hw hw0 hwt).trans (mul_le_mul' le_rfl (hB y))
    _ = (∫⁻ y, ∫⁻ c, a c ^ 2 / w c * G y c ∂μ ∂ν) * B :=
        lintegral_mul_const _ (hmeas.lintegral_prod_right' (ν := μ))
    _ = B * ∫⁻ c, a c ^ 2 / w c * ∫⁻ y, G y c ∂ν ∂μ := by
        rw [hswap, mul_comm]
        congr 1
        exact lintegral_congr fun c => lintegral_const_mul _ (hGc c)

end KineticRiesz.Impl.LaneM.Grad.QAsmYoung
