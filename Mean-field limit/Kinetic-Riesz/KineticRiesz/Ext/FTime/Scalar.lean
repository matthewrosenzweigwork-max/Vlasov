module
public import KineticRiesz.Ext.KRFluct.Dirac
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Scalar variation inequalities for the Fourier tightness argument. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

def scalarCost (k : ℕ) (ν : ℝ) (y d : ℂ) : ℝ :=
  1 + ‖y‖^(4*k) + (‖d‖ / ν)^((7:ℝ)/5)

def modeCost {d : ℕ} (q : ℝ) (k : ℕ) (Y D : PhaseE d → ℂ) (ξ : PhaseE d) : ℝ :=
  decay (q-3/(k:ℝ)) ξ ^ 2 * scalarCost k (1+‖ξ‖^2) (Y ξ) (D ξ)

variable {k : ℕ} {ν T s t : ℝ} {Y D : ℝ → ℂ}

theorem scalar_one (k : ℕ) (hν : 0 < ν) (y d : ℂ) :
    1 + (‖d‖ / ν)^((7:ℝ)/5) ≤ scalarCost k ν y d := by
  unfold scalarCost
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

theorem scalar_small (k : ℕ) (hν : 0 < ν) (y d : ℂ) :
    ‖y‖^k ≤ scalarCost k ν y d := by
  unfold scalarCost
  by_cases hy : ‖y‖ ≤ 1
  · exact (pow_le_one₀ (by positivity) hy).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  · exact (pow_le_pow_right₀ (le_of_not_ge hy) (by omega : k ≤ 4*k)).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

theorem scalar_large (k : ℕ) (hν : 0 < ν) (y d : ℂ) :
    ‖(k:ℂ) * y^(k-1) * d‖ ≤ (k:ℝ) * ν * scalarCost k ν y d := by
  have ha : ((‖y‖^(k-1)) : ℝ)^((7:ℝ)/2) ≤ 1 + ‖y‖^(4*k) := by
    by_cases hy : ‖y‖ ≤ 1
    · exact (Real.rpow_le_one (by positivity) (pow_le_one₀ (by positivity) hy)
        (by norm_num)).trans (le_add_of_nonneg_right (by positivity))
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [← Real.rpow_natCast ‖y‖ (4*k)]
    refine Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hy) ?_
    push_cast
    have hk : (↑(k-1) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := Real.young_inequality_of_nonneg (by positivity : 0 ≤ ‖y‖^(k-1))
    (by positivity : 0 ≤ ‖d‖ / ν)
    (by norm_num [Real.holderConjugate_iff] : Real.HolderConjugate (7/2) (7/5))
  have hb : ‖y‖^(k-1) * (‖d‖/ν) ≤ scalarCost k ν y d := by
    unfold scalarCost
    linarith [show 0 ≤ (‖d‖ / ν)^((7:ℝ)/5) by positivity, show 0 ≤ ‖y‖^(4*k) by positivity]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (k:ℝ)*ν))
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  field_simp

theorem scalar_deriv (k : ℕ) (hν : 0 < ν) (y d : ℂ) {a : ℝ} (ha : 0 < a) :
    ‖d‖ ≤ ν * (a^((2:ℝ)/7) * scalarCost k ν y d + a^(-(5:ℝ)/7)) := by
  have hx := Real.young_inequality_of_nonneg
    (by positivity : 0 ≤ ‖d‖ / ν) (by positivity : 0 ≤ a^(-(2:ℝ)/7))
    (by norm_num [Real.holderConjugate_iff] : Real.HolderConjugate (7/5) (7/2))
  rw [← Real.rpow_mul ha.le,show -(2:ℝ)/7*(7/2) = -1 by norm_num] at hx
  have hw : (‖d‖/ν) * a^(-(2:ℝ)/7) ≤ scalarCost k ν y d + a^(-(1:ℝ)) := by
    linarith [scalar_one k hν y d,show 0 ≤ a^(-(1:ℝ)) by positivity,
      show 0 ≤ (‖d‖ / ν)^((7:ℝ)/5) by positivity]
  have hh := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ a^((2:ℝ)/7))
  rw [mul_add,← Real.rpow_add ha,show (2:ℝ)/7 + -1 = -5/7 by norm_num,
    mul_left_comm,← Real.rpow_add ha,show (2:ℝ)/7 + -2/7 = 0 by norm_num,
    Real.rpow_zero,mul_one] at hh
  exact (div_le_iff₀' hν).mp hh

#print axioms scalar_large
#print axioms scalar_deriv
end KineticRiesz.Pro.Fluct
