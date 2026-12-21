module

public import KineticRiesz.Pro.ClassPairTail

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class


variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {Q : Ω → ℝ} {c C R : ℝ}

theorem PairTail.clip_cost (h : PairTail ν Q c C R)
    (hc : 0 < c) (hC : 0 ≤ C) (hr : 1 ≤ R) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (c * min |Q x| R)) ∂ν) ≤ ENNReal.ofReal (2*C) := by
  let G := {x | |Q x| ≤ R}.indicator (1 : Ω → ℝ≥0∞)
  let T := {x | R < |Q x|}
  let D := ENNReal.ofReal (Real.exp (c*R))
  have hT : MeasurableSet T := measurableSet_lt measurable_const h.meas.abs
  have hpt : ∀ x, ENNReal.ofReal (Real.exp (c * min |Q x| R)) =
      T.indicator (fun _ => D) x + ENNReal.ofReal (Real.exp (c * |Q x|)) * G x := by
    intro x
    by_cases hx : R < |Q x|
    · simp [T,G,D,hx,not_le.mpr hx,min_eq_right hx.le]
    · simp [T,G,hx,not_lt.mp hx]
  simp_rw [hpt]
  rw [lintegral_add_left (measurable_const.indicator hT),lintegral_indicator hT,setLIntegral_const,
    two_mul, ENNReal.ofReal_add hC hC]
  refine add_le_add ((mul_le_mul_right (h.tail R hr le_rfl) D).trans ?_) h.cost
  unfold D
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  calc Real.exp (c*R) * (C * Real.exp (-(2*c)*R)) =
      C * Real.exp (-(c*R)) := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
    _ ≤ C := mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith))

theorem PairTail.clip_excess (h : PairTail ν Q c C R)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 1 ≤ R)
    (hex : Real.exp (-(2*c)*R) ≤ a^2) (hQ : eLpNorm Q 2 ν ≤ ENNReal.ofReal B) :
    (∫⁻ x, ENNReal.ofReal (|Q x| - min |Q x| R) ∂ν) ≤ ENNReal.ofReal ((B^2+C)*a) := by
  let T := {x | R < |Q x|}
  have hT : MeasurableSet T := measurableSet_lt measurable_const h.meas.abs
  have hpt (x) : ENNReal.ofReal (|Q x| - min |Q x| R) ≤
      ENNReal.ofReal a * ‖Q x‖ₑ ^ 2 + T.indicator (fun _ => ENNReal.ofReal a⁻¹) x := by
    by_cases hx : R < |Q x|
    · rw [indicator_of_mem (show x ∈ T from hx), min_eq_right hx.le, Real.enorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_add
          (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul_iff_right₀ ha).mp
      rw [mul_add,mul_inv_cancel₀ ha.ne']
      nlinarith [mul_pos ha (show 0 < R by linarith),sq_nonneg (a * |Q x| - 1), mul_pos ha (abs_pos.mpr (show Q x ≠ 0 from
        abs_pos.mp (by linarith : 0 < |Q x|)))]
    · rw [min_eq_left (not_lt.mp hx), sub_self,ENNReal.ofReal_zero]
      exact bot_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left ((h.meas.enorm.pow_const (2:ℕ)).const_mul (ENNReal.ofReal a)),lintegral_indicator hT,setLIntegral_const,
    lintegral_const_mul _ (h.meas.enorm.pow_const _),
    KineticRiesz.Impl.LemMom.lintegral_sq_eq_eLpNorm ν Q h.meas.aestronglyMeasurable]
  refine (add_le_add (mul_le_mul_right (pow_le_pow_left₀ bot_le hQ 2) _)
    (mul_le_mul_right (h.tail R hr le_rfl) _)).trans ?_
  rw [← ENNReal.ofReal_pow hB, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (inv_pos.mpr ha).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ a * B^2 + a⁻¹ * (C * a^2) := by gcongr
    _ = _ := by field_simp

end KineticRiesz.Pro.Class
