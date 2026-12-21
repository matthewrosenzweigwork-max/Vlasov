module

public import KineticRiesz.Impl.LaneF.ExtraAux

/-!
# Provider for `KineticRiesz.LaneF.extra_four_iff` (quarantined until sealed)

Exports `KineticRiesz.Impl.LaneF.extra_four_iff` at exactly the frozen type. The proof is lane F's
(`Workers/F/impl/KineticRiesz/Impl/LaneF/Extra.lean`, eb01d28a…), re-homed by lane D on top of
`KineticRiesz.Impl.LaneF.ExtraAux`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneF

open KineticRiesz.LaneF KineticRiesz.Impl.LaneF.ExtraAux

set_option linter.unusedVariables false in
/-- l.383: "For p = 4 the exact additional condition is e < √5 - 2". -/
theorem extra_four_iff (d q : ℕ) (s : ℝ) (hq : 2 * q ≤ d) (hp : d - q = 4) :
    ExtraCond (d - q) (orbitExcess d q s) ↔ orbitExcess d q s < Real.sqrt 5 - 2 := by
  have hP : (4 : ℝ) ≤ ((d - q : ℕ) : ℝ) := by rw [hp]; norm_num
  rw [show ExtraCond (d - q) (orbitExcess d q s) ↔ PolyCond (d - q) (orbitExcess d q s) from
    extra_iff_poly_real _ _ hP (orbitExcess_nonneg d q s), PolyCond, hp]
  have he := orbitExcess_nonneg d q s
  set e := orbitExcess d q s
  push_cast
  have k : (2 : ℝ) - (4 + 2 * 4 / (4 - 2)) * e - 2 * e ^ 2 = 2 * (5 - (e + 2) ^ 2) := by ring
  rw [k]
  constructor
  · intro h
    have h5 : (e + 2) ^ 2 < 5 := by linarith
    have := (Real.lt_sqrt (by linarith : (0 : ℝ) ≤ e + 2)).2 h5
    linarith
  · intro h
    have h' : e + 2 < Real.sqrt 5 := by linarith
    have := (Real.lt_sqrt (by linarith : (0 : ℝ) ≤ e + 2)).1 h'
    linarith


end KineticRiesz.Impl.LaneF
