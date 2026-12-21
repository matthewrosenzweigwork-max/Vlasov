module

public import KineticRiesz.Impl.LaneG.FailEntSpecDisch
public import KineticRiesz.Impl.LaneD.PairI1Pos

/-!
# th:failure (iv), node Fiv2 (pairs, `s > 0`): the I1-pos premise discharged (lane F)

The I1-pos premise `hI1` of the staged conditional helper `klDiv_failLaw_ge_pair_of_I1pos_only`
(FailEntSpecDisch; Fiv2d4-8 with `hspec` already discharged by D's `pairCentral_spec_ae_all`) is
discharged by D's proved export `i1pos d s` (KineticRiesz.Impl.LaneD.PairI1Pos, R191; statement
byte-identical to the FAILURE_SPLIT I1-pos text; provenance: lane D, reviewer B).

* `klDiv_failLaw_ge_pair` — UNCONDITIONAL: the lower half of I4-J+ for pairs (`2 ≤ d`, `0 < s < d`),
  source sec:jointentropy l.6434-6469.

Author F. Consumer: Fiv6 (I4-J+ assembly, lower half, `d ≥ 2`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter InformationTheory ProbabilityTheory KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure

variable {d : ℕ}

/-- **Fiv2 (pairs, `s > 0`), unconditional.** Lower half of I4-J+ for `2 ≤ d`, `0 < s < d`. -/
theorem klDiv_failLaw_ge_pair (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hsd : s < d) (hlam : 0 < lam) (hδ : IsFailData d s δ) :
    ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((((grpSize d : ℝ) - 1) / grpSize d * ((d : ℝ) / s - 1) - ε) *
          (((grpSize d * n : ℕ) : ℝ) * Real.log ((grpSize d * n : ℕ) : ℝ))) ≤
        klDiv (failLaw δ s j lam n) (prodLaw (failF δ s) (grpSize d * n)) :=
  klDiv_failLaw_ge_pair_of_I1pos_only δ hd hs hsd hlam hδ (KineticRiesz.Impl.LaneD.PairI1Pos.i1pos d s)

end KineticRiesz.Impl.LaneG.FailEnt
