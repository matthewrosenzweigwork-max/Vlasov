module
public import KineticRiesz.Pro.MainCFixedAJ

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneA.ForceC1

attribute [local instance] sigmaFinite_volume_pos isAddHaarMeasure_volume_pos isAddHaarMeasure_volume_phase

variable {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow
variable {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    {P : ℕ → ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

variable {e a' c₀ c₁ c₂ κ p ξ γ s h₀ : ℝ} {Cp : ℝ → ℝ}

theorem clip_moment_index {E : ℝ} (hξ : 0 < ξ) :
    ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ 2*E + 2 ≤ ξ * j := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*E+2)/ξ)
  refine ⟨2*(k+1),even_two_mul _,by omega,?_⟩
  push_cast
  nlinarith [(div_lt_iff₀ hξ).mp hk]

theorem clip_Young_coeff (hr : 0 < r) (E R m : ℝ) :
    (r^(-(2*E+1)) * Real.exp (6*m))⁻¹ * (R * r^(-E))^2 =
    R^2 * r * Real.exp (-6*m) := by
  have he : (r^(-(2*E+1)))⁻¹ * (r^(-E))^2 = r := by
    rw [Real.rpow_neg hr.le (2*E+1),inv_inv,sq,← Real.rpow_add hr,← Real.rpow_add hr,
      show 2*E+1+(-E+-E) = 1 by ring, Real.rpow_one]
  rw [mul_inv,← Real.exp_neg, ← neg_mul, mul_pow]
  calc
    _ = R^2 * ((r^(-(2*E+1)))⁻¹ * (r^(-E))^2) * Real.exp (-6*m) := by ring
    _ = _ := by rw [he]

theorem clip_poly_numeric {E R C m : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hm : 1 ≤ m) (hC : 0 ≤ C) {j : ℕ} (hj : 2*E + 2 ≤ ξ * j) :
    (r^(-(2*E+1)))⁻¹ * (R * r^(-E))^2 +
      r^(-(2*E+1)) * ((C * r^(2*ξ))/(m*r^ξ/2))^j ≤ (R^2 + (2*C)^j) * r := by
  have he : (r^(-(2*E+1)))⁻¹ * (R * r^(-E))^2 = R^2*r := by
    simpa using clip_Young_coeff hr E R 0
  rw [he,add_mul]
  refine add_le_add le_rfl ?_
  have hsc : C * r^(2*ξ)/(m*r^ξ/2) ≤ 2*C * r^ξ := by
    rw [show 2*ξ = ξ+ξ by ring,Real.rpow_add hr,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ C * r^ξ * r^ξ by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsc j)
    (by positivity : 0 ≤ r^(-(2*E+1)))).trans ?_
  rw [mul_pow,mul_left_comm,← Real.rpow_mul_natCast hr.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.rpow_add hr]
  exact (Real.rpow_le_rpow_of_exponent_ge hr hr1 (show 1 ≤ -(2*E+1) + ξ*(j:ℝ) by nlinarith)).trans_eq
    (Real.rpow_one _)

#print axioms clip_poly_numeric
end KineticRiesz.Pro.MainC
