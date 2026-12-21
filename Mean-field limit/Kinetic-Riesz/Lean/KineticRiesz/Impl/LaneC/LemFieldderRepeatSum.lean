module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import KineticRiesz.Exponents.Defs

/-!
# lem:fieldder, node eq:repeat: scalar part (l.2220-2250)

The lag and dyadic bookkeeping of eq:repeat. The source integrates
`L^{ρ-1}∫_0^H σ(L+σ)^{-α}dσ` with a case split `α < 2`, `α > 2`, and splits the velocity cutoff
term at `σ = L/δ_L`. We use one exponent `b ∈ (max(2e,0), min(1, α-1))` instead:
`(L+σ)^{-a} ≤ L^{-(a-b)}σ^{-b}` (`0 ≤ b ≤ a`) and `min(B₁,B₂) ≤ B₁^θ B₂^{1-θ}`, `θ = 1 - b/α`.
Every scale-`L` term is then `≤ C L^{ρ-α+b} σ^{-b}`, with `ρ - α + b > 0` and `b < 1`; this
also covers `α = 2`, which the source's case split omits. Same final bound.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set KineticRiesz KineticRiesz.Exponents
open scoped ENNReal

/-- `(L+σ)^{-a} ≤ L^{-(a-b)}σ^{-b}` for `0 ≤ b ≤ a`. -/
theorem rpow_sum_neg_le {L σ a b : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hb : 0 ≤ b) (hba : b ≤ a) :
    (L + σ) ^ (-a) ≤ L ^ (-(a - b)) * σ ^ (-b) := by
  have h1 : (L + σ) ^ (-a) = (L + σ) ^ (-(a - b)) * (L + σ) ^ (-b) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  rw [h1]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hL (by linarith) (by linarith))
    (Real.rpow_le_rpow_of_nonpos hσ (by linarith) (by linarith)) (by positivity) (by positivity)

/-- `min(B₁,B₂) ≤ B₁^θ B₂^{1-θ}`, in the form used: `Q ≤ B₁`, `Q ≤ B₂`. -/
theorem le_rpow_interp {Q B1 B2 θ : ℝ} (hQ : 0 ≤ Q) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hQ1 : Q ≤ B1)
    (hQ2 : Q ≤ B2) : Q ≤ B1 ^ θ * B2 ^ (1 - θ) := by
  rcases hQ.eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg (Real.rpow_nonneg (hQ.trans hQ1) _)
      (Real.rpow_nonneg (hQ.trans hQ2) _)
  · calc Q = Q ^ θ * Q ^ (1 - θ) := by rw [← Real.rpow_add h]; simp
      _ ≤ B1 ^ θ * B2 ^ (1 - θ) :=
        mul_le_mul (Real.rpow_le_rpow hQ hQ1 h0) (Real.rpow_le_rpow hQ hQ2 (by linarith))
          (Real.rpow_nonneg hQ _) (Real.rpow_nonneg (hQ.trans hQ1) _)

/-- `∫_{t₀}^t (t-w)^{-b} dw ≤ H^{1-b}/(1-b)` for `0 ≤ t - t₀ ≤ H`, `0 ≤ b < 1`. -/
theorem lintegral_lag_rpow_le {t₀ t H b : ℝ} (h0 : t₀ ≤ t) (hH : t - t₀ ≤ H) (hb1 : b < 1) :
    ∫⁻ w in Ioc t₀ t, ENNReal.ofReal ((t - w) ^ (-b)) ≤ ENNReal.ofReal (H ^ (1 - b) / (1 - b)) := by
  have hii : IntervalIntegrable (fun w : ℝ => (t - w) ^ (-b)) volume t₀ t := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := t - t₀) (b := 0)
      (by linarith : -1 < -b)).comp_sub_left t
    simpa only [sub_sub_cancel, sub_zero] using h
  have hint : IntegrableOn (fun w : ℝ => (t - w) ^ (-b)) (Ioc t₀ t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).1 hii
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc t₀ t)] fun w : ℝ => (t - w) ^ (-b) :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun w hw =>
      Real.rpow_nonneg (by linarith [hw.2]) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le h0,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-b)) t, sub_self,
    integral_rpow (Or.inl (by linarith : -1 < -b)),
    Real.zero_rpow (by linarith : -b + 1 ≠ 0), sub_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show -b + 1 = 1 - b by ring]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) hH (by linarith))
    (by linarith)

/-- The dyadic sum `∑_m (2^{-m})^c = (1 - 2^{-c})⁻¹` for `c > 0`. -/
theorem dyadic_tsum_eq {c : ℝ} (hc : 0 < c) :
    ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ c) =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-c))⁻¹) := by
  have e : ∀ m : ℕ, ((2 : ℝ) ^ (-(m : ℝ))) ^ c = ((2 : ℝ) ^ (-c)) ^ m := fun m => by
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hq : (2 : ℝ) ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq0 : 0 ≤ (2 : ℝ) ^ (-c) := by positivity
  simp_rw [e, ENNReal.ofReal_pow hq0]
  rw [ENNReal.tsum_geometric, ENNReal.ofReal_inv_of_pos (by linarith),
    ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one]

/-- Choice of the single exponent `b` (table rows: `d ≥ 3`, `e < 1/2`, `α > 1`):
`0 < b < 1`, `b ≤ α - 1` and `ρ - α + b > 0` (`ρ - α = -2e`, `ρ + 1 - α = 2x_* > 0`). -/
theorem repeat_exponent {d : ℕ} {e : ℝ} (hd : 3 ≤ d) (he : e < 1 / 2) (hα : 1 < alpha d e) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ b ≤ alpha d e - 1 ∧ 0 < rho d e - alpha d e + b := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlt : max (2 * e) 0 < min 1 (alpha d e - 1) := by
    refine lt_min (max_lt (by linarith) (by norm_num)) (max_lt ?_ (by linarith))
    unfold alpha; linarith
  refine ⟨(max (2 * e) 0 + min 1 (alpha d e - 1)) / 2, ?_, ?_, ?_, ?_⟩
  · linarith [le_max_right (2 * e) 0]
  · linarith [min_le_left 1 (alpha d e - 1)]
  · linarith [min_le_right 1 (alpha d e - 1)]
  · have h2 : rho d e - alpha d e = -(2 * e) := by unfold rho alpha; ring
    rw [h2]; linarith [le_max_left (2 * e) 0]

end KineticRiesz.Impl.LaneC.LemFieldderAux
