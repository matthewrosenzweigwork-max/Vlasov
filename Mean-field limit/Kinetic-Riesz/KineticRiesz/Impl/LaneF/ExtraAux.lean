module

public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.LaneF.ExtraCond
public import KineticRiesz.Frozen.LaneF.PolyCond
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Real-variable lemmas for lane F's eq:extra providers (l.377-383)

Provenance: copied verbatim from lane F's `Workers/F/impl/KineticRiesz/Impl/LaneF/Extra.lean`
(sha256 eb01d28a3fd54a3c710f84b36034c66b00bb38f8214e85675761c0aec65cf0e6; coordinator replay of
its earlier version c4181a10…: rc=0, axiom-clean). It is placed in its own namespace so that the three
provider modules can share it without exporting clashing names. Assembled by lane D (reviewer: F).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneF.ExtraAux

open KineticRiesz.LaneF

/-- Real-variable form of eq:extra ⇔ eq:poly, for `P ≥ 4` and `e ≥ 0`. -/
theorem extra_iff_poly_real (P e : ℝ) (hP : 4 ≤ P) (he : 0 ≤ e) :
    (1 + e) / P < (1 - 2 * e / (P - 2)) / (P - 2 + 2 * e) ↔
      0 < 2 - (P + 2 * P / (P - 2)) * e - 2 * e ^ 2 := by
  have h2 : 0 < P - 2 := by linarith
  have hP0 : 0 < P := by linarith
  have hD : 0 < P - 2 + 2 * e := by linarith
  have k1 : 1 - 2 * e / (P - 2) = (P - 2 - 2 * e) / (P - 2) := by
    field_simp
  have k2 : 2 - (P + 2 * P / (P - 2)) * e - 2 * e ^ 2 =
      (2 * (P - 2) - P ^ 2 * e - 2 * (P - 2) * e ^ 2) / (P - 2) := by
    field_simp
    ring
  rw [k1, k2, div_div, div_lt_div_iff₀ hP0 (mul_pos h2 hD), div_pos_iff_of_pos_right h2]
  have key : (P - 2 - 2 * e) * P - (1 + e) * ((P - 2) * (P - 2 + 2 * e)) =
      2 * (P - 2) - P ^ 2 * e - 2 * (P - 2) * e ^ 2 := by ring
  constructor <;> intro h <;> linarith

/-- eq:poly holds below `2/(P+5)`, for `P ≥ 4` and `e ≥ 0`. -/
theorem poly_of_lt_two_div_real (P e : ℝ) (hP : 4 ≤ P) (he : 0 ≤ e) (hlt : e < 2 / (P + 5)) :
    0 < 2 - (P + 2 * P / (P - 2)) * e - 2 * e ^ 2 := by
  have h2 : 0 < P - 2 := by linarith
  have h5 : 0 < P + 5 := by linarith
  have hu : 0 < 2 - e * (P + 5) := by
    have := (lt_div_iff₀ h5).1 hlt
    linarith
  have k2 : 2 - (P + 2 * P / (P - 2)) * e - 2 * e ^ 2 =
      (2 * (P - 2) - P ^ 2 * e - 2 * (P - 2) * e ^ 2) / (P - 2) := by
    field_simp
    ring
  rw [k2]
  apply div_pos _ h2
  -- with u = 2 - e(P+5) ∈ (0,2]:  g (P+5)² = 2(3P²+P-42) + u(P³+5P²+8P-16) - 2(P-2)u²
  set u := 2 - e * (P + 5) with hu_def
  have hu2 : u ≤ 2 := by nlinarith
  have hid : (2 * (P - 2) - P ^ 2 * e - 2 * (P - 2) * e ^ 2) * (P + 5) ^ 2 =
      2 * (3 * P ^ 2 + P - 42) + u * (P ^ 3 + 5 * P ^ 2 + 8 * P - 16) - 2 * (P - 2) * u ^ 2 := by
    rw [hu_def]; ring
  have hpos : 0 < 2 * (3 * P ^ 2 + P - 42) + u * (P ^ 3 + 5 * P ^ 2 + 8 * P - 16)
      - 2 * (P - 2) * u ^ 2 := by
    have hA : 0 < 2 * (3 * P ^ 2 + P - 42) := by nlinarith
    have hB : 2 * (P - 2) * u ^ 2 ≤ 4 * (P - 2) * u := by
      have : u ^ 2 ≤ 2 * u := by nlinarith
      nlinarith
    have hC : 0 ≤ u * (P ^ 3 + 5 * P ^ 2 + 4 * P - 8) := by
      apply mul_nonneg hu.le
      nlinarith
    nlinarith
  have h52 : 0 < (P + 5) ^ 2 := by positivity
  by_contra hneg
  replace hneg := not_lt.1 hneg
  have : (2 * (P - 2) - P ^ 2 * e - 2 * (P - 2) * e ^ 2) * (P + 5) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hneg h52.le
  linarith

theorem orbitExcess_nonneg (d q : ℕ) (s : ℝ) : 0 ≤ orbitExcess d q s := le_max_right _ _

end KineticRiesz.Impl.LaneF.ExtraAux
