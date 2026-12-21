module
public import KineticRiesz.Ext.KRTag.Coefficient
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d m : ℕ} {T : ℝ≥0} {L : ℝ}

theorem force_taylor {F : Pos d → Pos d} {C : ℝ≥0} (hd : Differentiable ℝ F)
    (hL : LipschitzWith C (fderiv ℝ F)) (x y : Pos d) :
    ‖F x - F y - fderiv ℝ F y (x-y)‖ ≤ C * ‖x-y‖ * ‖x-y‖ := by
  let A := fderiv ℝ F y
  let g (z : Pos d) := F z - A z
  have hg (z : Pos d) : HasFDerivAt g (fderiv ℝ F z - A) z :=
    (hd z).hasFDerivAt.sub A.hasFDerivAt
  have hb (z : Pos d) (hz : z ∈ Metric.closedBall y ‖x-y‖) :
      ‖fderiv ℝ g z‖ ≤ C * ‖x-y‖ := by
    rw [(hg z).fderiv,← dist_eq_norm]
    exact (hL.dist_le_mul z y).trans (mul_le_mul_of_nonneg_left
      (Metric.mem_closedBall.mp hz) C.2)
  have hx : x ∈ Metric.closedBall y ‖x-y‖ := by simp [Metric.mem_closedBall,dist_eq_norm]
  have hy := Metric.mem_closedBall_self (x := y) (norm_nonneg (x-y))
  have h := (convex_closedBall y ‖x-y‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hg z).differentiableAt) hb hy hx
  rw [show F x - F y - fderiv ℝ F y (x-y) = g x - g y from by
    unfold g A
    rw [map_sub]
    abel]
  exact h

theorem force_scaled_taylor {F : Pos d → Pos d} {C : ℝ≥0}
    (hd : Differentiable ℝ F) (hL : LipschitzWith C (fderiv ℝ F))
    (x y : Pos d) {r : ℝ} (hr : 0 < r) :
    ‖r • (F x - F y) - fderiv ℝ F y (r • (x-y))‖ ≤
      (C:ℝ) / r * ‖r • (x-y)‖ ^ 2 := by
  rw [map_smul,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs, abs_of_pos hr]
  apply le_trans (mul_le_mul_of_nonneg_left (force_taylor hd hL x y) hr.le)
  exact le_of_eq (by field_simp)

#print axioms force_scaled_taylor
end KineticRiesz.Pro.Tagged
