import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic

/-! `field_sup_bound`: `‖K * h‖_∞ ≤ 4π ‖h‖_∞ + ‖h‖₁` (the manuscript). -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric
open scoped ENNReal

theorem measurable_coulombForce : Measurable coulombForce := by
  unfold coulombForce
  fun_prop

/-- Version of `field_sup_bound` with an explicit almost-everywhere bound `M` on `h`. -/
theorem field_sup_bound_of_ae_le (h : Space → ℝ) (hint : Integrable h) {M : ℝ}
    (hM : ∀ᵐ y, |h y| ≤ M) (x : Space) :
    Integrable (fun y => h y • coulombForce (x - y)) ∧
      ‖∫ y, h y • coulombForce (x - y)‖ ≤ 4 * Real.pi * M + ∫ y, ‖h y‖ := by
  set Φ : Space → ℝ := fun y => M * nearKernel (x - y) + ‖h y‖ with hΦ
  have hΦint : Integrable Φ :=
    ((integrable_nearKernel.comp_sub_left x).const_mul M).add hint.norm
  have hmeas : AEStronglyMeasurable (fun y => h y • coulombForce (x - y)) volume :=
    hint.aestronglyMeasurable.smul
      ((measurable_coulombForce.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  have hbound : ∀ᵐ y, ‖h y • coulombForce (x - y)‖ ≤ Φ y := by
    filter_upwards [hM] with y hy
    have hy0 : 0 ≤ M := (abs_nonneg _).trans hy
    rw [norm_smul, norm_coulombForce, Real.norm_eq_abs, hΦ]
    simp only
    have hn : 0 ≤ nearKernel (x - y) := nearKernel_nonneg _
    by_cases h1 : ‖x - y‖ < 1
    · have : nearKernel (x - y) = (‖x - y‖ ^ 2)⁻¹ := by
        simp [nearKernel, Set.indicator, h1]
      rw [this]
      have : |h y| * (‖x - y‖ ^ 2)⁻¹ ≤ M * (‖x - y‖ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hy (by positivity)
      have := norm_nonneg (h y)
      linarith
    · have hle : (‖x - y‖ ^ 2)⁻¹ ≤ 1 := by
        have h1' : 1 ≤ ‖x - y‖ := not_lt.mp h1
        have : 1 ≤ ‖x - y‖ ^ 2 := by nlinarith
        exact inv_le_one_of_one_le₀ this
      have : |h y| * (‖x - y‖ ^ 2)⁻¹ ≤ |h y| := by
        calc |h y| * (‖x - y‖ ^ 2)⁻¹ ≤ |h y| * 1 :=
              mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ = |h y| := mul_one _
      have h2 : 0 ≤ M * nearKernel (x - y) := mul_nonneg hy0 hn
      have h3 : ‖h y‖ = |h y| := Real.norm_eq_abs _
      linarith
  have hF : Integrable (fun y => h y • coulombForce (x - y)) :=
    hΦint.mono' hmeas hbound
  refine ⟨hF, ?_⟩
  calc ‖∫ y, h y • coulombForce (x - y)‖ ≤ ∫ y, ‖h y • coulombForce (x - y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, Φ y := integral_mono_ae hF.norm hΦint hbound
    _ = 4 * Real.pi * M + ∫ y, ‖h y‖ := by
        rw [hΦ, integral_add ((integrable_nearKernel.comp_sub_left x).const_mul M) hint.norm,
          integral_const_mul, integral_sub_left_eq_self (fun y => nearKernel y) volume x,
          integral_nearKernel]
        ring

/-- **Node `field_sup_bound`.** For `h` integrable and essentially bounded,
`K * h` is given by an absolutely convergent integral and
`‖(K * h)(x)‖ ≤ 4π ‖h‖_∞ + ‖h‖₁` for every `x`. -/
theorem field_sup_bound (h : Space → ℝ) (hint : Integrable h) (hbdd : MemLp h ∞ volume)
    (x : Space) :
    Integrable (fun y => h y • coulombForce (x - y)) ∧
      ‖∫ y, h y • coulombForce (x - y)‖ ≤
        4 * Real.pi * (eLpNorm h ∞ volume).toReal + ∫ y, ‖h y‖ := by
  refine field_sup_bound_of_ae_le h hint (M := (eLpNorm h ∞ volume).toReal) ?_ x
  have hfin : eLpNorm h ∞ volume ≠ ∞ := hbdd.eLpNorm_lt_top.ne
  filter_upwards [enorm_ae_le_eLpNormEssSup h volume] with y hy
  rw [eLpNorm_exponent_top hint.aestronglyMeasurable] at hfin ⊢
  have := ENNReal.toReal_mono hfin hy
  simpa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using this

end TerminalFieldCoulomb.Potential
