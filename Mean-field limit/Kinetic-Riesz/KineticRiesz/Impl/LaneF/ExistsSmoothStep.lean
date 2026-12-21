module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Provider for `KineticRiesz.LaneF.exists_smooth_step` (l.4071-4072; quarantined until sealed)

Exports `KineticRiesz.Impl.LaneF.exists_smooth_step` at exactly the frozen type.
Provenance: lane F's `Workers/F/impl/KineticRiesz/Impl/LaneF/Choices.lean`
(sha256 31d7b8c2da2cd1ddf115622d8785d79e2b45a3217c12e4ae9bf795a3df681c9a, FREEZE-4 version), split by lane D
(reviewer: F) into one provider module per anchor; the proof text is unchanged.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneF

theorem exists_smooth_step :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) ∧
      ∀ r : ℝ, 1 ≤ r → χ r = 1 := by
  refine ⟨fun r => Real.smoothTransition (2 * r - 1),
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
    fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun r hr => Real.smoothTransition.one_of_one_le (by linarith)⟩

end KineticRiesz.Impl.LaneF
