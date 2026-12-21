module
public import KineticRiesz.Pro.PrManyOwnPhysical

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

theorem grid_clipped_mean_rate {x a b p K W C κ ω : ℝ} (hx : 1 ≤ x)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 1) (hp : b ≤ a*(p-1))
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ' : 1-κ ≤ K*x^(-2 : ℝ))
    (hω : ω ≤ W*x^(-1 : ℝ)) :
    2*x^a*(1-κ) + x^a*(1-κ^2) + (x^a/2)*ω + (x^a)^(1-p)*C/2 ≤
      (4*K+W/2+C/2+1)*x^(-b) := by
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have haB : (x^a) * x^(-2 : ℝ) ≤ x^(-b) := by
    rw [← Real.rpow_add hxp]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith
  have haW : (x^a) * x^(-1 : ℝ) ≤ x^(-b) := by
    rw [← Real.rpow_add hxp]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith
  have haC : (x^a)^(1-p) ≤ x^(-b) := by
    rw [← Real.rpow_mul hxp.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    nlinarith only [hp]
  have hκ'' : 1-κ^2 ≤ 2*(1-κ) := by nlinarith [sq_nonneg (1-κ)]
  have h1 := mul_le_mul_of_nonneg_left hκ' (Real.rpow_nonneg hxp.le a)
  have h2 := mul_le_mul_of_nonneg_left hκ'' (Real.rpow_nonneg hxp.le a)
  have h3 := mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ x^a/2)
  have h4 := mul_le_mul_of_nonneg_left haB hK
  have h5 := mul_le_mul_of_nonneg_left haW hW
  have h6 := mul_le_mul_of_nonneg_right haC hC
  nlinarith only [h1,h2,h3,h4,h5,h6,Real.rpow_nonneg hxp.le (-b)]

theorem grid_clipped_variance_rate {x a b γ W D ω : ℝ} (hx : 1 ≤ x)
    (hW : 0 ≤ W) (hD : 0 < D) (hγ : 2*a + 2*b + γ ≤ 1)
    (hω : ω ≤ W*x^(-1:ℝ)) :
    (64*(x^a)^2*ω)/(D*x^(-b))^2 ≤ (64*W/D^2)*x^(-γ) := by
  have hxp := zero_lt_one.trans_le hx
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hω (by positivity))
    (by positivity : 0 ≤ (D*x^(-b))^2)).trans ?_
  rw [mul_pow,←Real.rpow_mul_natCast hxp.le a 2,←Real.rpow_mul_natCast hxp.le (-b) 2]
  simp only [Nat.cast_ofNat]
  have h : x^(a*2) * x^(-1:ℝ) / x^(-b*2) ≤ x^(-γ) := by
    rw [← Real.rpow_add hxp, ← Real.rpow_sub hxp]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith
  have he :
      64*x^(a*2)*(W*x^(-1:ℝ))/(D^2*x^(-b*2)) =
      (64*W/D^2)*(x^(a*2)*x^(-1:ℝ)/x^(-b*2)) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem grid_clipped_tail_rate {x a b γ p C D κ : ℝ} (hx : 1 ≤ x)
    (hC : 0 ≤ C) (hκ : 1/2 ≤ κ) (hD : 0 < D) (hγ : b+γ ≤ a*(p-1)) :
    (κ^2)⁻¹ * (x^a)^(1-p)*C/(2*(D*x^(-b))) ≤ (2*C/D)*x^(-γ) := by
  have hxp := zero_lt_one.trans_le hx
  have hκ' : 0 < κ := by linarith
  have hκi : (κ^2)⁻¹ ≤ 4 := by
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < κ^2)).2
    nlinarith only [sq_nonneg (κ-1/2),hκ]
  have hxp1 : 0 < x^(-b) := Real.rpow_pos_of_pos hxp _
  have hD' : 0 < 2*(D*x^(-b)) := by positivity
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκi
      (Real.rpow_nonneg (Real.rpow_nonneg hxp.le _) _)) hC) hD'.le).trans ?_
  have hh : (x^a)^(1-p) / x^(-b) ≤ x^(-γ) := by
    rw [←Real.rpow_mul hxp.le,←Real.rpow_sub hxp]
    apply Real.rpow_le_rpow_of_exponent_le hx
    nlinarith only [hγ]
  rw [show 4*(x^a)^(1-p)*C/(2*(D*x^(-b))) = (2*C/D)*((x^a)^(1-p)/x^(-b)) by ring]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end KineticRiesz.Pro.PrMany
