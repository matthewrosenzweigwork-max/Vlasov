module

public import KineticRiesz.Impl.LaneG.FailEntPosDisch
public import KineticRiesz.Impl.LaneG.FailEntTripleDens

/-!
# th:failure (iv), node Fiv2: the lower half of I4-J+ over the whole `s > 0` range

Source sec:jointentropy l.6434-6469: `H(Q°_N | (f°)^{⊗N}) ≥ ((m-1)/m (d/s - 1) - ε) N log N` eventually,
for pairs (`2 ≤ d`, `0 < s < d`) and triples (`d = 1`, `0 < s < 1`).

* pairs: lane F's staged `klDiv_failLaw_ge_pair` (FailEntPosDisch; UNCONDITIONAL via D's `i1pos`);
* triples: lane F's staged `klDiv_failLaw_ge_triple_of_reg` (FailEntTripleDens), which needs
  `IsFailData1Reg d s δ` for `IsProbDensity (failF δ s)` at `d = 1` (LANES 37).

`klDiv_failLaw_ge_pos` takes that `d = 1` regularity as the guarded premise `hreg`, byte-identical to the
first `d = 1` guard of Fiii4-pos v2 (C's 03b13d34, accepted by B, LANES 53): a numbers-only burden on `δ`
that is vacuous for `2 ≤ d` and that the th:failure `d = 1` provider's `δ` (from D's
`exists_isFailData_reg_disp_one`) already carries. No other premise beyond the range and `IsFailData`.

Author D (LANES 57; reviewer B). Consumer: Fiv6 (I4-J+ assembly, lower half).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.TriEnt

open MeasureTheory Set Filter InformationTheory ProbabilityTheory KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

/-- **Fiv2 (`s > 0`, pairs and triples).** Lower half of I4-J+ for `0 < s < d`; the `d = 1` regularity
`hreg` is the Fiii4-pos v2 guard verbatim. -/
theorem klDiv_failLaw_ge_pos (δ : FailData d) {s lam : ℝ} (hs : 0 < s) (hsd : s < d)
    (hlam : 0 < lam) (hδ : IsFailData d s δ) (hreg : d = 1 → IsFailData1Reg d s δ) :
    ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((((grpSize d : ℝ) - 1) / grpSize d * ((d : ℝ) / s - 1) - ε) *
          (((grpSize d * n : ℕ) : ℝ) * Real.log ((grpSize d * n : ℕ) : ℝ))) ≤
        klDiv (failLaw δ s j lam n) (prodLaw (failF δ s) (grpSize d * n)) := by
  by_cases hd : 2 ≤ d
  · exact klDiv_failLaw_ge_pair δ hd hs hsd hlam hδ
  · exact klDiv_failLaw_ge_triple_of_reg δ hd hs hsd hlam hδ (hreg (eq_one_of_triple hd hs hsd))

end KineticRiesz.Impl.LaneD.TriEnt
