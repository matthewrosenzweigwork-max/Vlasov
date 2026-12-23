module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# th:round, node TR6b2: the random-matching product bound (source l.7258-7259)

`∏_{j=1}^{N/2} (1 + (M-1)/(2j-1)) ≤ exp((M-1)(1 + log(N/2)))`, `M ≥ 1`: each factor is at most
`exp((M-1)/j)` and `∑_{j ≤ n} 1/j ≤ 1 + log n` (Mathlib `harmonic_le_one_add_log`).
The identity `E_{m,m'} M^{#cycles} = ∏ (1 + (M-1)/(2j-1))` is TR6b1. Consumer: TR6c. Unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

/-- TR6b2 (product bound, l.7259): `∏_{j=1}^{n} (1 + (M-1)/(2j-1)) ≤ exp((M-1)(1 + log n))`
for `M ≥ 1`; with `n = N/2` this is `≤ exp(C' M log N)`. -/
theorem prod_one_add_div_odd_le {M : ℝ} (hM : 1 ≤ M) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + (M - 1) / (2 * j + 1)) ≤ Real.exp ((M - 1) * (1 + Real.log n)) := by
  have hM0 : 0 ≤ M - 1 := by linarith
  have hfac : ∀ j ∈ Finset.range n, (1 + (M - 1) / (2 * j + 1)) ≤
      Real.exp ((M - 1) * (1 / ((j : ℝ) + 1))) := by
    intro j _
    refine (Real.add_one_le_exp _).trans' ?_
    rw [add_comm, mul_one_div]
    gcongr
    linarith
  calc ∏ j ∈ Finset.range n, (1 + (M - 1) / (2 * j + 1))
      ≤ ∏ j ∈ Finset.range n, Real.exp ((M - 1) * (1 / ((j : ℝ) + 1))) :=
        Finset.prod_le_prod₀ (fun j _ => by positivity) hfac
    _ = Real.exp ((M - 1) * ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp ((M - 1) * (1 + Real.log n)) := by
        gcongr
        have h := harmonic_le_one_add_log n
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
        simpa [one_div] using h

end KineticRiesz.Impl.LaneG.Round
