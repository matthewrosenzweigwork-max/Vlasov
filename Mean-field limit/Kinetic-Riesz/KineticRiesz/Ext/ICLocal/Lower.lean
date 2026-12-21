module
public import KineticRiesz.Ext.ICLocal.Weight
public import Mathlib.Tactic.FieldSimp

/-! A fixed cone of directions detects the separation of two supporting slopes. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.IC
open MeasureTheory Filter Set Metric Topology
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

theorem cone_center (u : X) : ∃ a : X, ‖a‖ ≤ 1/2 ∧ inner ℝ u a = ‖u‖ / 2 := by
  by_cases hu : u = 0
  · exact ⟨0, by norm_num, by simp [hu]⟩
  have h := norm_pos_iff.mpr hu
  refine ⟨(2 * ‖u‖)⁻¹ • u,?_,?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (show (2 * ‖u‖)⁻¹ * ‖u‖ = 1/2 by field_simp).le
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

theorem cone_bound (u a : X) (ha : ‖a‖ ≤ 1/2) (hu : inner ℝ u a = ‖u‖ / 2)
    (x : X) (hx : x ∈ ball a (1/8)) :
    x ∈ ball (0:X) 1 ∧ 1/2 ≤ traceWeight x ∧ ‖u‖ / 4 ≤ inner ℝ u x := by
  rw [mem_ball, dist_eq_norm] at hx
  have hxn : ‖x‖ ≤ 5/8 := by
    linarith [norm_add_le (x-a) a, show ‖x-a+a‖ = ‖x‖ by rw [sub_add_cancel]]
  refine ⟨mem_ball_zero_iff.mpr (by linarith),?_,?_⟩
  · refine le_trans ?_ (le_max_left _ _)
    nlinarith [norm_nonneg x]
  · have hax : ‖a-x‖ < 1/8 := by rwa [norm_sub_rev]
    have hb := ((le_abs_self _).trans (abs_real_inner_le_norm u (a-x))).trans
      (mul_le_mul_of_nonneg_left hax.le (norm_nonneg _))
    rw [inner_sub_right, hu] at hb
    linarith [norm_nonneg u]

#print axioms cone_bound
end KineticRiesz.Pro.IC
