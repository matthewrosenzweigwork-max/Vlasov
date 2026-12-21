module

public import KineticRiesz.Impl.LaneN.Packet.Section0

/-! # lem:packet section 0c: domain-generic `CkBOn` (H ruling, Workers/H/SECTION0C_RULING.txt, sha256 980f34e0292fd3101864a21c6678a701db278de19d90b6502205e3683702ba83)
Author: Lane N (Haiku 5.5), 2026-12-15. Reviewer: H.
`CkB` (Section0) is stated on `Pos d` only. `CkBOn` is the same predicate on any normed domain, and
`CkB_iff_CkBOn` is `Iff.rfl`. Consumers on `Pos d` keep `CkB`; statements on other normed domains
(for example `Phase d`) use `CkBOn`.
Phase norm convention, to be stated in every `Phase d` statement: `Phase d = Pos d × Pos d` carries the
sup (product) norm, as the plan's sup-norm balls do.
Definitions and one rfl lemma only. Section0 is not edited. The `@[expose]` attribute is on the definition
only: Lean accepts it on defs, not on theorems (the theorem body is never needed across modules). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneN.Packet

/-- domain-generic form of CkB; on Phase d = Pos d x Pos d the norm is the product (sup) norm, as for every statement on Phase d in the plan. -/
@[expose] def CkBOn (k : ℕ) (K : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) : Prop :=
  ContDiff ℝ k f ∧ ∀ j ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ K

theorem CkB_iff_CkBOn {d : ℕ} {k : ℕ} {K : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Pos d → F) : CkB k K f ↔ CkBOn k K f := Iff.rfl

end KineticRiesz.Impl.LaneN.Packet

end
