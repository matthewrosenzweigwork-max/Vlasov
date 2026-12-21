module

public import KineticRiesz.LaneG.RoundMatchProd

/-!
# th:round, node TR6b1: the sequential-exposure recurrence for random matchings (source l.7251-7258)

"Fix the first matching and expose the second one edge at a time. With `2j` endpoints left, precisely
one of the `2j-1` possible partners of a chosen endpoint closes its path." Abstract form: a quantity
`F` with `F 0 ≤ 1` and `F (r+1) ≤ (M + 2r) F r` (one closing choice with factor `M`, `2r` joining
choices with factor `1`) satisfies `F r ≤ ∏_{j<r} (M + 2j) = (2r-1)!! ∏_{j<r} (1 + (M-1)/(2j+1))
≤ (2r-1)!! exp((M-1)(1 + log r))` (with TR6b2). The per-step inequality is supplied by TR6c for the
matching sum. Consumer: TR6c. Unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

open Finset
open scoped ENNReal

/-- TR6b1 (sequential exposure, l.7251-7258): if exposing one more partner multiplies by at most
`M` (closing, one choice) plus `2r` (joining two paths, `2r` choices), then after `r` steps the total
is at most `∏_{j<r} (M + 2j)`. -/
theorem le_prod_of_matching_recurrence {M : ℝ≥0∞} {F : ℕ → ℝ≥0∞} (h0 : F 0 ≤ 1)
    (hs : ∀ r : ℕ, F (r + 1) ≤ (M + 2 * r) * F r) :
    ∀ r : ℕ, F r ≤ ∏ j ∈ range r, (M + 2 * j)
  | 0 => by simpa using h0
  | r + 1 => by
    rw [prod_range_succ, mul_comm]
    exact (hs r).trans (by gcongr; exact le_prod_of_matching_recurrence h0 hs r)

/-- `∏_{j<n} (M + 2j) = (2n-1)!! · ∏_{j<n} (1 + (M-1)/(2j+1))`. -/
theorem prod_add_two_mul_eq (M : ℝ) (n : ℕ) :
    ∏ j ∈ range n, (M + 2 * j) =
      (∏ j ∈ range n, (2 * (j : ℝ) + 1)) * ∏ j ∈ range n, (1 + (M - 1) / (2 * j + 1)) := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- TR6b (combined): under the sequential-exposure recurrence with `M ≥ 1`, after `r` steps the
total is at most `(2r-1)!! · exp((M-1)(1 + log r))`; i.e. the expectation over the `(2r-1)!!`
matchings is at most `exp((M-1)(1 + log r))`. -/
theorem matching_recurrence_bound {M : ℝ} (hM : 1 ≤ M) {F : ℕ → ℝ≥0∞} (h0 : F 0 ≤ 1)
    (hs : ∀ r : ℕ, F (r + 1) ≤ (ENNReal.ofReal M + 2 * r) * F r) (r : ℕ) :
    F r ≤ ENNReal.ofReal ((∏ j ∈ range r, (2 * (j : ℝ) + 1)) *
      Real.exp ((M - 1) * (1 + Real.log r))) := by
  refine (le_prod_of_matching_recurrence h0 hs r).trans ?_
  have hfac : ∀ j ∈ range r, ENNReal.ofReal M + 2 * (j : ℝ≥0∞) = ENNReal.ofReal (M + 2 * j) := by
    intro j _
    rw [ENNReal.ofReal_add (by linarith) (by positivity)]
    congr 1
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  rw [prod_congr rfl hfac, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => by
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [prod_add_two_mul_eq]
  gcongr
  exact prod_one_add_div_odd_le hM r

end KineticRiesz.Impl.LaneG.Round
