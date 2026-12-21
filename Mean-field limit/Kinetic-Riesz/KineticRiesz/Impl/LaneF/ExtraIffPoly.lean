module

public import KineticRiesz.Impl.LaneF.ExtraAux

/-!
# Provider for `KineticRiesz.LaneF.extra_iff_poly` (quarantined until sealed)

Exports `KineticRiesz.Impl.LaneF.extra_iff_poly` at exactly the frozen type. The proof is lane F's
(`Workers/F/impl/KineticRiesz/Impl/LaneF/Extra.lean`, eb01d28a…), re-homed by lane D on top of
`KineticRiesz.Impl.LaneF.ExtraAux`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneF

open KineticRiesz.LaneF KineticRiesz.Impl.LaneF.ExtraAux

set_option linter.unusedVariables false in
/-- l.377: "Equivalently, for p ≥ 4 the additional condition is eq:poly". -/
theorem extra_iff_poly (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d) (hp : 4 ≤ d - q) :
    ExtraCond (d - q) (orbitExcess d q s) ↔ PolyCond (d - q) (orbitExcess d q s) := by
  have hP : (4 : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast hp
  exact extra_iff_poly_real _ _ hP (orbitExcess_nonneg d q s)

end KineticRiesz.Impl.LaneF
