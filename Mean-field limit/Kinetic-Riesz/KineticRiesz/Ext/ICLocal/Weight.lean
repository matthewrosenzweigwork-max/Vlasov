module
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! A compactly supported C¹ weight for the integrated trace estimate. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.IC
open MeasureTheory Filter Set Metric Topology
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

def traceWeight (x : X) : ℝ := max (1 - ‖x‖ ^ 2) 0

theorem traceWeight_continuous : Continuous (traceWeight (n := n)) := by
  unfold traceWeight
  fun_prop

theorem traceWeight_zero {x : X} (h : x ∉ ball (0 : X) 1) : traceWeight x = 0 := by
  simp only [mem_ball, dist_zero_right, not_lt] at h
  exact max_eq_right (by nlinarith)

theorem traceWeight_compact : HasCompactSupport (traceWeight (n := n)) :=
  HasCompactSupport.intro (isCompact_closedBall _ 1) fun _ hx =>
    traceWeight_zero (fun h => hx (ball_subset_closedBall h))

theorem pos_square_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [max_eq_right ht.le, mul_zero]
    refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with u hu
    rw [max_eq_right (show u ≤ 0 from hu.le)]
    norm_num
  · rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [ball_mem_nhds (0:ℝ) hε] with x hx
    simp only [mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    simp only [max_self, mul_zero, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (max x 0))]
    rcases le_total x 0 with h|h
    · rw [max_eq_right h]
      simpa using mul_nonneg hε.le (abs_nonneg x)
    · rw [max_eq_left h, abs_of_nonneg h]
      rw [abs_of_nonneg h] at hx
      exact (sq x).le.trans (mul_le_mul_of_nonneg_right hx.le h)
  · rw [max_eq_left ht.le]
    have h : HasDerivAt (fun s : ℝ => s ^ 2) (2*t) t := by
      simpa using (hasDerivAt_id' t).fun_pow 2
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    rw [max_eq_left (show 0 ≤ u from hu.le)]

theorem traceWeight_square_diff (x : X) :
    DifferentiableAt ℝ (fun y : X => traceWeight y ^ 2) x :=
  ((pos_square_deriv _).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (1:ℝ))).differentiableAt

theorem traceWeight_square_partial (x : X) (i : Fin n) :
    fderiv ℝ (fun y : X => traceWeight y ^ 2) x (EuclideanSpace.single i 1) =
      -(4 * traceWeight x * x i) := by
  have h := (pos_square_deriv _).comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (1:ℝ))
  unfold traceWeight
  dsimp only [Function.comp_def] at h
  rw [h.fderiv]
  simp [EuclideanSpace.inner_single_right]
  <;> ring

#print axioms traceWeight_square_partial
end KineticRiesz.Pro.IC
