module
public import KineticRiesz.Impl.LaneM.Grad.QAsmCS
public import KineticRiesz.Pro.GradOuterBase

/-! # Exterior products for the second-range mean
The fourth power estimates for the field and velocity shift give the
product of their two rates by Cauchy–Schwarz. Only the energy functions
must be measurable, not the good event or the kernel remainder.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.PropGradientAux
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
  {a₀ : Phase d → ℝ} {C₀ : ℝ} {ψ : ℝ → ℝ} {χ : Pos d → ℝ}

open KineticRiesz.Impl.LaneM.Grad.QAsmCS
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A U V J : Ω → ℝ≥0∞} {a b c L D : ℝ}

theorem qasm_exterior_product (hA : Measurable A) (hU : Measurable U)
    (hA4 : ∫⁻ x, (A x)^2 ∂μ ≤ ENNReal.ofReal (a^4))
    (hU4 : ∫⁻ x, (U x)^2 ∂μ ≤ ENNReal.ofReal (b^4)) :
    ∫⁻ x, A x * U x ∂μ ≤ ENNReal.ofReal ((a*b)^2) := by
  have h := lintegral_mul_sq_le_prod μ hA hU (measurable_const (a := 1))
    (fun _ => one_ne_zero) (fun _ => ENNReal.one_ne_top)
  simp only [div_one,one_mul] at h
  have hh := h.trans (mul_le_mul' hA4 hU4)
  rw [← ENNReal.ofReal_mul (by positivity),← mul_pow,
    show (a*b)^4 = ((a*b)^2)^2 by ring, ENNReal.ofReal_pow (sq_nonneg _)] at hh
  have hs := ENNReal.rpow_le_rpow hh (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at hs
  norm_num at hs
  exact hs

theorem qasm_exterior_three (hA : Measurable A) (hU : Measurable U)
    (hV : Measurable V) (hJ : Measurable J)
    (hA4 : ∫⁻ x, (A x)^2 ∂μ ≤ ENNReal.ofReal (a^4))
    (hU4 : ∫⁻ x, (U x)^2 ∂μ ≤ ENNReal.ofReal (b^4))
    (hV4 : ∫⁻ x, (V x)^2 ∂μ ≤ ENNReal.ofReal (b^4))
    (hJ4 : ∫⁻ x, (J x)^2 ∂μ ≤ ENNReal.ofReal (b^4)) :
    ∫⁻ x, A x * (U x + (V x + J x)) ∂μ ≤ ENNReal.ofReal (3*(a*b)^2) := by
  simp_rw [mul_add]
  rw [lintegral_add_left (show Measurable (fun x => A x * U x) from hA.mul hU),lintegral_add_left (show Measurable (fun x => A x * V x) from hA.mul hV)]
  refine (add_le_add (qasm_exterior_product hA hU hA4 hU4)
    (add_le_add (qasm_exterior_product hA hV hA4 hV4)
      (qasm_exterior_product hA hJ hA4 hJ4))).trans_eq ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  congr 1
  ring

theorem qasm_exterior_moment (hA : Measurable A) (hU : Measurable U)
    (hV : Measurable V) (hJ : Measurable J)
    (hA4 : ∫⁻ x, (A x)^2 ∂μ ≤ ENNReal.ofReal (a^4))
    (hU4 : ∫⁻ x, (U x)^2 ∂μ ≤ ENNReal.ofReal (b^4))
    (hV4 : ∫⁻ x, (V x)^2 ∂μ ≤ ENNReal.ofReal (b^4))
    (hJ4 : ∫⁻ x, (J x)^2 ∂μ ≤ ENNReal.ofReal (b^4))
    {Y F : Ω → ℝ≥0∞} {E : Set Ω}
    (hY : ∫⁻ x, Y x ∂μ ≤ ENNReal.ofReal c) (hc : 0 ≤ c)
    (hf : ∀ x ∈ E, F x ≤ ENNReal.ofReal (L^2) * A x * (U x + (V x + J x)) +
      ENNReal.ofReal (D^2) * Y x) :
    ∫⁻ x, E.indicator F x ∂μ ≤ ENNReal.ofReal (L^2 * (3*(a*b)^2) + D^2*c) := by
  have h := qasm_exterior_three hA hU hV hJ hA4 hU4 hV4 hJ4
  refine (lintegral_mono (indicator_le fun x hx => hf x hx)).trans ?_
  simp_rw [mul_assoc]
  rw [lintegral_add_left (show Measurable (fun x => ENNReal.ofReal (L^2) * (A x * (U x + (V x + J x)))) from measurable_const.mul (hA.mul (hU.add (hV.add hJ)))),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg _)]
  exact add_le_add (mul_le_mul_right h _) (mul_le_mul_right hY _)
#print axioms qasm_exterior_moment
end KineticRiesz.Impl.LaneC.PropGradientAux
