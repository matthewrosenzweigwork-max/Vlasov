module

public import KineticRiesz.Pro.MainCSamePowers

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


def sameConstant (S C K M L a k : ℝ) :=
  4*(S+C)*L*k + (2*C*K + 2*max (4*M) 2 * S * K * a) * k^2 + 4*max (4*M) 2 * S * K * k + 2

theorem sameConstant_nonneg {S C K M L a k : ℝ}
    (hS : 0 ≤ S) (hC : 0 ≤ C) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hk : 0 ≤ k) : 0 ≤ sameConstant S C K M L a k := by
  unfold sameConstant
  positivity

theorem coeffs_le {S C K M L a k r τ α s B b : ℝ}
    (hS : 0 ≤ S) (hC : 0 ≤ C) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hk : 0 ≤ k) (hr : 0 < r) (hr1 : r ≤ 1)
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hα : 1+s ≤ α)
    (hb : 0 ≤ b) (hB : 1 ≤ 2*B) (hcomp : b ≤ k*B) :
    let D := sameConstant S C K M L a k * r^(-α)
    b * (4*(S+C)*(L*r^(-(2+s)))*τ +
      (2*C*(K*r^(-(1+s))) + 2*max (4*M) 2*S*(K*r^(-(1+s)))*a)*b) ≤
      D * (B*(τ/r) + B^2) ∧
    4*max (4*M) 2*S*(K*r^(-(1+s)))*b+1 ≤ D*B := by
  intro D
  let A := 4*(S+C)*L*k
  let E := (2*C*K + 2*max (4*M) 2 * S * K * a) * k^2
  let F := 4*max (4*M) 2 * S * K * k
  have hA : 0 ≤ A := by unfold A; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hB' : 0 ≤ B := by linarith
  have hm := Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_le_neg hα)
  have hm' : r^(-(2+s)) ≤ r^(-α)*r⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hU := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (show -α ≤ 0 by linarith)
  constructor
  · rw [mul_add,mul_add D]
    apply add_le_add
    · calc
        _ ≤ k*B*(4*(S+C)*(L*(r^(-α)*r⁻¹))*τ) := by gcongr
        _ = (A*r^(-α)) * (B*(τ/r)) := by unfold A; ring
        _ ≤ D * (B*(τ/r)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (show A ≤ A + E + F + 2 by linarith) (by positivity)
    · calc
        _ ≤ k*B*((2*C*(K*r^(-α)) + 2*max (4*M) 2*S*(K*r^(-α))*a)*(k*B)) := by gcongr
        _ = (E*r^(-α)) * B^2 := by unfold E; ring
        _ ≤ D * B^2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (show E ≤ A + E + F + 2 by linarith) (by positivity)
  · calc
      _ ≤ 4*max (4*M) 2*S*(K*r^(-α))*(k*B)+ (2*B)*r^(-α) :=
        add_le_add (by gcongr) (one_le_mul_of_one_le_of_one_le hB hU)
      _ = ((F+2)*r^(-α))*B := by unfold F; ring
      _ ≤ D*B := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show F + 2 ≤ A + E + F + 2 by linarith) (by positivity)) hB'

#print axioms coeffs_le

end KineticRiesz.Pro.MainC
