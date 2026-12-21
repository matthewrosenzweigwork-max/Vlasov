module

public import KineticRiesz.Impl.LaneG.FailEntUpperV2
public import KineticRiesz.Impl.LaneD.PairI1Log
public import KineticRiesz.Impl.LaneC.FailIII.Fiii4Pos

/-!
# th:failure (iv), node Fiv3: the I4-J0 v2 obligation, unconditional (lane F)

`fiv3` proves the Fiv3 obligation of Workers/G/shared/I4J0_v2.lean.txt (sha256 73c74de9…, PRD-45, accepted by B):
the `s = 0` full-law entropy `c N² ≤ H(failLaw | f^{⊗N}) ≤ C N²` for `2 ≤ d` and failure data `δ`. The statement
body is byte-identical to the interface's obligation `example` (generated and checked by Workers/F/tools/gen_Fiv3.py),
with the two range premises of that obligation (`2 ≤ d`, `IsFailData d 0 δ`) as binders.

Proof: the staged conditional `failure_I4J0_of_I1log_Fiii4pos_only_v2` (F, R207; LANES 43, 53), with
* I1-log discharged by D's proved `PairI1Log.i1log` (R211; provenance D), and
* Fiii4-pos v2 discharged by C's proved `FailIII.fiii4_pos` at `s = 0` (R212; provenance C).

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEntFiv3

open MeasureTheory Set Filter Topology KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

/-- **Fiv3** (I4-J0 v2 at `failLaw δ 0`, `2 ≤ d`). -/
theorem fiv3 (d : ℕ) (δ : FailData d) (hd : 2 ≤ d) (hδ : IsFailData d 0 δ) :
  ∀ lam : ℝ, 0 < lam → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal (c * ((grpSize d * n : ℕ) : ℝ) ^ 2) ≤
      InformationTheory.klDiv (failLaw δ 0 j lam n) (prodLaw (failF δ 0) (grpSize d * n)) ∧
    InformationTheory.klDiv (failLaw δ 0 j lam n) (prodLaw (failF δ 0) (grpSize d * n)) ≤
      ENNReal.ofReal (C * ((grpSize d * n : ℕ) : ℝ) ^ 2)
 := KineticRiesz.Impl.LaneG.FailEnt.failure_I4J0_of_I1log_Fiii4pos_only_v2 δ hd hδ
  (KineticRiesz.Impl.LaneD.PairI1Log.i1log d) (KineticRiesz.Impl.LaneC.FailIII.fiii4_pos d 0 δ)

end KineticRiesz.Impl.LaneG.FailEntFiv3
