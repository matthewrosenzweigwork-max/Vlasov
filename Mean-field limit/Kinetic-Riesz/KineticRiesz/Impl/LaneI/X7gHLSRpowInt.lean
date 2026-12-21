module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false

/-!
# X7g IC.6.5c (part 2a): the power integral `∫_{(0,b)} c t^(r-2) dt` for `1 < r`

Used in the strong `L^r` bound for the centred maximal function (IC.6.5c, Tonelli step).
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHLS

open MeasureTheory Set
open scoped ENNReal

/-- `∫⁻_{(0,b)} ofReal (c t^(r-2)) = ofReal (c b^(r-1) / (r-1))` for `1 < r`, `0 < b`, `0 ≤ c`. -/
lemma lintegral_Ioo_rpow_eq {r b c : ℝ} (hr : 1 < r) (hb : 0 < b) (hc : 0 ≤ c) :
    ∫⁻ t in Ioo 0 b, ENNReal.ofReal (c * t ^ (r - 2)) = ENNReal.ofReal (c * b ^ (r - 1) / (r - 1)) := by
  have hint : IntegrableOn (fun t : ℝ => c * t ^ (r - 2)) (Ioc 0 b) := by
    have h0 : IntervalIntegrable (fun t : ℝ => t ^ (r - 2)) volume 0 b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (h0.const_mul c).1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] fun t : ℝ => c * t ^ (r - 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hc (Real.rpow_nonneg ht.1.le _)
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hb.le,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : r - 2 + 1 ≠ 0)]
  have e : r - 2 + 1 = r - 1 := by ring
  rw [e]
  ring

end KineticRiesz.Impl.LaneI.X7gHLS
