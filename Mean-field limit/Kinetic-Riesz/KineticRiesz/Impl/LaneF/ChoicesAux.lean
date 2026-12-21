module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Helper `stepDown` for lane F's `exists_dyadicPartition` provider (l.4063-4066)

Provenance: lane F's `Workers/F/impl/KineticRiesz/Impl/LaneF/Choices.lean`
(sha256 31d7b8c2da2cd1ddf115622d8785d79e2b45a3217c12e4ae9bf795a3df681c9a, FREEZE-4 version), split by lane D
(reviewer: F) into one provider module per anchor; the proof text is unchanged.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneF.ChoicesAux

/-- `ψ(r) = smoothTransition (2 - r)`: `1` on `(-∞,1]`, `0` on `[2,∞)`. -/
noncomputable def stepDown (r : ℝ) : ℝ := Real.smoothTransition (2 - r)

theorem stepDown_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) stepDown :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem stepDown_of_le_one {r : ℝ} (h : r ≤ 1) : stepDown r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem stepDown_of_two_le {r : ℝ} (h : 2 ≤ r) : stepDown r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

end KineticRiesz.Impl.LaneF.ChoicesAux
