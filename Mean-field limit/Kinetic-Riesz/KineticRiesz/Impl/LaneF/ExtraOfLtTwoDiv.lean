module

public import KineticRiesz.Impl.LaneF.ExtraAux

/-!
# Provider for `KineticRiesz.LaneF.extra_of_lt_two_div` (quarantined until sealed)

Exports `KineticRiesz.Impl.LaneF.extra_of_lt_two_div` at exactly the frozen type. The proof is lane F's
(`Workers/F/impl/KineticRiesz/Impl/LaneF/Extra.lean`, eb01d28a…), re-homed by lane D on top of
`KineticRiesz.Impl.LaneF.ExtraAux`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneF

open KineticRiesz.LaneF KineticRiesz.Impl.LaneF.ExtraAux

set_option linter.unusedVariables false in
/-- l.381-382: "e < 2/(p+5) suffices for every p ≥ 4". -/
theorem extra_of_lt_two_div (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d) (hp : 4 ≤ d - q)
    (he : orbitExcess d q s < 2 / (((d - q : ℕ) : ℝ) + 5)) :
    ExtraCond (d - q) (orbitExcess d q s) := by
  have hP : (4 : ℝ) ≤ ((d - q : ℕ) : ℝ) := by exact_mod_cast hp
  exact (extra_iff_poly_real _ _ hP (orbitExcess_nonneg d q s)).2
    (poly_of_lt_two_div_real _ _ hP (orbitExcess_nonneg d q s) he)

end KineticRiesz.Impl.LaneF
