import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.Newton

/-! `newton_formula` (the manuscript): `g * ψ_a (x) = ∫ ψ_a(y) / max(‖x‖, ‖y‖) dy`
for a radial nonnegative mollifier.  Also the internal definitions `K_a`, `K_L`, `g * ψ_a`,
`g_L` used by `prep_kernel_split`. -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

/-- The potential `g(x) = ‖x‖⁻¹` (value `0` at `0` in Lean's convention, never used). -/
noncomputable def coulombPotential (x : Space) : ℝ := ‖x‖⁻¹

/-- A smooth radial probability density supported in the closed unit ball. -/
structure IsRadialMollifier (ψ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  radial : ∀ x y : Space, ‖x‖ = ‖y‖ → ψ x = ψ y
  nonneg : ∀ x, 0 ≤ ψ x
  integral_eq_one : ∫ x, ψ x = 1
  tsupport_subset : tsupport ψ ⊆ closedBall (0 : Space) 1

/-- The rescaling `ψ_a(x) = a⁻³ ψ(x/a)`. -/
noncomputable def mollScale (ψ : Space → ℝ) (a : ℝ) (x : Space) : ℝ := (a ^ 3)⁻¹ * ψ (a⁻¹ • x)

/-- `g * ψ_a (x) = ∫ ψ_a(y) ‖x - y‖⁻¹ dy`. -/
noncomputable def potentialSmooth (ψ : Space → ℝ) (a : ℝ) (x : Space) : ℝ :=
  ∫ y, mollScale ψ a y * ‖x - y‖⁻¹

/-- `g_L = g - g * ψ_a`. -/
noncomputable def potentialLocal (ψ : Space → ℝ) (a : ℝ) (x : Space) : ℝ :=
  coulombPotential x - potentialSmooth ψ a x

/-- `K_a(x) = (K * ψ_a)(x) = ∫ ψ_a(y) K(x - y) dy`. -/
noncomputable def kernelSmooth (ψ : Space → ℝ) (a : ℝ) (x : Space) : Space :=
  ∫ y, mollScale ψ a y • coulombForce (x - y)

/-- `K_L = K - K_a`. -/
noncomputable def kernelLocal (ψ : Space → ℝ) (a : ℝ) (x : Space) : Space :=
  coulombForce x - kernelSmooth ψ a x

/-- Radial nonnegative functions: Newton's formula with real-valued integrals. -/
theorem integral_newton_radial {ρ : Space → ℝ} (hm : Measurable ρ) (h0 : ∀ y, 0 ≤ ρ y)
    (hr : ∀ x y : Space, ‖x‖ = ‖y‖ → ρ x = ρ y) (x : Space) :
    ∫ y, ρ y * ‖x - y‖⁻¹ = ∫ y, ρ y * (max ‖x‖ ‖y‖)⁻¹ := by
  set R : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (ρ (r • axisVec)) with hR
  have hRm : Measurable R := by simp only [hR]; fun_prop
  have hρR : ∀ y : Space, ENNReal.ofReal (ρ y) = R ‖y‖ := by
    intro y
    simp only [hR]
    congr 1
    exact hr _ _ (by simp [norm_smul, norm_axisVec])
  have key := lintegral_newton hRm x
  rw [integral_eq_lintegral_of_nonneg_ae, integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    have e1 : ∀ y : Space, ENNReal.ofReal (ρ y * ‖x - y‖⁻¹) =
        R ‖y‖ * ENNReal.ofReal (‖x - y‖⁻¹) := fun y => by
      rw [ENNReal.ofReal_mul (h0 y), hρR]
    have e2 : ∀ y : Space, ENNReal.ofReal (ρ y * (max ‖x‖ ‖y‖)⁻¹) =
        R ‖y‖ * ENNReal.ofReal ((max ‖x‖ ‖y‖)⁻¹) := fun y => by
      rw [ENNReal.ofReal_mul (h0 y), hρR]
    simp_rw [e1, e2]
    exact key
  · exact Filter.Eventually.of_forall (fun y => mul_nonneg (h0 y) (by positivity))
  · exact (hm.mul (by fun_prop)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun y => mul_nonneg (h0 y) (by positivity))
  · exact (hm.mul (by fun_prop)).aestronglyMeasurable

namespace IsRadialMollifier

variable {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ)
include hψ

theorem mollScale_nonneg {a : ℝ} (ha : 0 < a) (y : Space) : 0 ≤ mollScale ψ a y := by
  unfold mollScale
  exact mul_nonneg (by positivity) (hψ.nonneg _)

theorem mollScale_radial {a : ℝ} (y z : Space) (h : ‖y‖ = ‖z‖) :
    mollScale ψ a y = mollScale ψ a z := by
  unfold mollScale
  rw [hψ.radial (a⁻¹ • y) (a⁻¹ • z) (by rw [norm_smul, norm_smul, h])]

theorem continuous_mollScale (a : ℝ) : Continuous (mollScale ψ a) := by
  unfold mollScale
  exact continuous_const.mul (hψ.smooth.continuous.comp (continuous_const_smul _))

theorem integral_mollScale {a : ℝ} (ha : 0 < a) : ∫ y, mollScale ψ a y = 1 := by
  unfold mollScale
  rw [integral_const_mul]
  have := Measure.integral_comp_smul (μ := (volume : Measure Space)) ψ a⁻¹
  rw [this, hψ.integral_eq_one]
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [h3]
  have : |((a⁻¹) ^ 3)⁻¹| = a ^ 3 := by
    rw [inv_pow, inv_inv]; exact abs_of_pos (by positivity)
  rw [this]
  simp
  field_simp

theorem norm_le_of_mollScale_ne_zero {a : ℝ} (ha : 0 < a) {y : Space}
    (hy : mollScale ψ a y ≠ 0) : ‖y‖ ≤ a := by
  unfold mollScale at hy
  have h1 : ψ (a⁻¹ • y) ≠ 0 := fun h => hy (by rw [h, mul_zero])
  have h2 : a⁻¹ • y ∈ tsupport ψ := subset_tsupport _ h1
  have h3 := hψ.tsupport_subset h2
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ha.le] at h3
  rw [inv_mul_le_iff₀ ha] at h3
  linarith

/-- **Node `newton_formula`.** For a smooth radial mollifier supported in `B₁`,
`g * ψ_a (x) = ∫ ψ_a(y) / max(‖x‖, ‖y‖) dy` for every `x` and `a > 0`. -/
theorem newton_formula {a : ℝ} (ha : 0 < a) (x : Space) :
    potentialSmooth ψ a x = ∫ y, mollScale ψ a y * (max ‖x‖ ‖y‖)⁻¹ := by
  unfold potentialSmooth
  exact integral_newton_radial (hψ.continuous_mollScale a).measurable (hψ.mollScale_nonneg ha)
    (fun y z h => hψ.mollScale_radial y z h) x

end IsRadialMollifier

end TerminalFieldCoulomb.Potential
