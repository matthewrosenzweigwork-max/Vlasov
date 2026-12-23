module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- Absolute conditioning error before division by the probability of the
single joint event. Applies to the empirical log-density, which is only L². -/
theorem joint_cond_log_weighted {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {E : Set α} (hE : MeasurableSet E) {X : α → ℝ}
    (hX : MemLp X 2 μ) :
    |(∫ x in E, X x ∂μ) - μ.real E * (∫ x, X x ∂μ)| ≤
      Real.sqrt (μ.real E * (1 - μ.real E)) * Real.sqrt (∫ x, (X x)^2 ∂μ) := by
  let p := μ.real E
  let I : α → ℝ := E.indicator (fun _ => 1)
  let Y : α → ℝ := fun x => I x - p
  have hI : MemLp I 2 μ := (memLp_const (1 : ℝ)).indicator hE.nullMeasurableSet
  have hY : MemLp Y 2 μ := hI.sub (memLp_const p)
  have hXi : Integrable X μ := hX.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hIX : Integrable (fun x => I x * X x) μ := hI.integrable_mul hX
  have hEqI : (fun x => I x * X x) = E.indicator X := by
    funext x
    by_cases hx : x ∈ E <;> simp [I,hx]
  have hEq : (∫ x, Y x * X x ∂μ) = (∫ x in E, X x ∂μ) - p * (∫ x, X x ∂μ) := by
    simp only [Y,sub_mul]
    rw [integral_sub hIX (hXi.const_mul p), integral_const_mul, hEqI, integral_indicator hE]
  have hIint : (∫ x, I x ∂μ) = p := by
    rw [show I = E.indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator hE, integral_const]
    simp [p,smul_eq_mul]
  have hYsq (x : α) : Y x ^ 2 = (1 - 2 * p) * I x + p ^ 2 := by
    by_cases hx : x ∈ E
    · simp [Y,I,hx]; ring
    · simp [Y,I,hx]
  have hYInt : (∫ x, Y x ^ 2 ∂μ) = p * (1 - p) := by
    simp_rw [hYsq]
    rw [integral_add ((hI.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).const_mul _)
      (integrable_const _),integral_const_mul, hIint, integral_const, probReal_univ, one_smul]
    ring
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hY) (by simpa only [ENNReal.ofReal_ofNat] using hX)
  have hSqY : (∫ x, ‖Y x‖ ^ (2 : ℝ) ∂μ) = p * (1 - p) := by
    simpa only [Real.rpow_two, sq_abs, Real.norm_eq_abs] using hYInt
  have hSqX : (∫ x, ‖X x‖ ^ (2 : ℝ) ∂μ) = ∫ x, X x ^ 2 ∂μ := by
    simp only [Real.rpow_two, sq_abs, Real.norm_eq_abs]
  rw [hSqY,hSqX,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hh
  rw [← hEq]
  refine (norm_integral_le_integral_norm (fun x => Y x * X x)).trans ?_
  simpa only [norm_mul] using hh

/-- The joint measure of the parameters is tilted by its own event probability;
this bound requires no positive uniform lower bound for the pointwise probabilities. -/
theorem parameter_weight_L1 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {w : α → ℝ} (hw : Integrable w μ)
    (_hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (hw1 : ∀ᵐ x ∂μ, w x ≤ 1) (hμw : 0 < ∫ x, w x ∂μ) :
    ∫ x, |w x / (∫ z, w z ∂μ) - 1| ∂μ ≤ 2 * (1 - ∫ x, w x ∂μ) / ∫ x, w x ∂μ := by
  let p := ∫ z, w z ∂μ
  have hp : 0 < p := hμw
  have hle : p ≤ 1 := by
    have h := integral_mono_ae hw (integrable_const (1 : ℝ)) hw1
    simpa using h
  have hall : ∀ᵐ x ∂μ, |w x / p - 1| ≤ ((1 - w x) + (1 - p)) / p := by
    filter_upwards [hw1] with x hx
    rw [div_sub_one hp.ne',abs_div,abs_of_pos hp]
    refine div_le_div_of_nonneg_right ?_ hp.le
    exact (abs_sub_le (w x) 1 p).trans_eq (by rw [abs_of_nonpos (by linarith),abs_of_nonneg (by linarith)]; ring)
  have hI : Integrable (fun x => ((1 - w x) + (1 - p)) / p) μ :=
    (((integrable_const (1 : ℝ)).sub hw).add (integrable_const (1 - p))).div_const _
  have hJ : Integrable (fun x => |w x / p - 1|) μ :=
    ((hw.div_const p).sub (integrable_const (1 : ℝ))).abs
  refine (integral_mono_ae hJ hI hall).trans_eq ?_
  have hsub : Integrable (fun x => 1 - w x) μ := (integrable_const (1 : ℝ)).sub hw
  rw [integral_div, integral_add hsub (integrable_const (1 - p))]
  have he : (∫ x, 1 - w x ∂μ) = 1 - p := by
    rw [integral_sub (integrable_const (1 : ℝ)) hw]
    simp [p]
  rw [he, integral_const, probReal_univ, one_smul]
  dsimp [p]
  ring

end KineticRiesz.Impl.LaneH.SlowUltra
