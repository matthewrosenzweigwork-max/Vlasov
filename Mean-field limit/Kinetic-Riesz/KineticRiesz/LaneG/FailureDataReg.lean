module

public import KineticRiesz.LaneG.FailureLawData

/-!
# th:failure: regularity of the triple data (`IsFailData1Reg`, `d = 1`)

LANES 37 (F's finding / G's gap G2): `IsFailData` (module `FailureDataAdm`, unchanged) does not make
`Y ↦ tripleU s (meanZeroLift Y) a` measurable or continuous on `tsupport δ.χ`, and the I1-tri v2
interface does not bridge this (its `V` is unrelated to `tripleNbhd`). Source l.6132-6144: the
limiting incoming velocities `U₋` of the triple members depend continuously on the central phase near
the displaced reference (sec:triple, l.6026-6138), and `f° = law(C, P + U₋)` (eq:fixed) is smooth.

`IsFailData1Reg d s δ` is a separate internal helper predicate on the numbers in `δ` only: every
member's limiting incoming velocity is continuous on the support of the central-phase density `χ`.
It is never a th:failure binder and puts no condition on any law. Only the `d = 1` consumers take it
(for `2 ≤ d`, `χ` is unused). Burden: F5 must prove it for the concrete bundle that the th:failure
provider uses (D, after the lem_local seal, through I1-tri: `tripleU = U₋` on `tsupport χ`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open Set KineticRiesz.LaneG

/-- Regularity of the triple data (`d = 1` consumers only): for every member `a`, the limiting
incoming velocity `tripleU s (meanZeroLift Y) a` is continuous in the mean-zero central phase `Y`
on the support of its density `χ`. -/
@[expose] def IsFailData1Reg (d : ℕ) (s : ℝ) (δ : FailData d) : Prop :=
  ∀ a : Fin 3, ContinuousOn (fun Y : Config d 2 => tripleU s (meanZeroLift Y) a) (tsupport δ.χ)

end KineticRiesz.Impl.LaneG.Failure
