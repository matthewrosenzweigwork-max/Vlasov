module

public import KineticRiesz.Exponents.Defs

/-!
# App. A tables for d = 3, 4 (l.8571-8600)

CHECKED-HELPER candidates (statement-audited by lane G). Not anchors.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Exponents

/-- d = 3, column [0,c₀] of the table at l.8574-8576 (all c, exact). -/
theorem d3_first_range : ∀ c ∈ Set.Icc (0 : ℝ) 0.38,
    (∀ i, bPowers 3 0.402 0.19598 c i ≤ -0.00094) ∧ basePower 3 0.402 0.19598 c ≤ -0.00094 := by
  rintro c ⟨h0, h1⟩
  have hz1 := min_le_left (451 / 250 * c) (2 / 3 * (1 - 451 / 500 * c))
  have hz2 := min_le_right (451 / 250 * c) (2 / 3 * (1 - 451 / 500 * c))
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp only [bPowers, zExp, beta, alpha, theta, xStar] <;>
      norm_num <;>
      rcases le_total c (0.27716) with hc | hc <;> nlinarith
  · simp [basePower, theta, alpha, xStar]; norm_num; nlinarith

/-- d = 3, column [c₀,c₁]; (q,m₀) interpolated per eq:params l.1834-1841, η_* = .39 (l.2148). -/
theorem d3_second_range : ∀ c ∈ Set.Icc (0.38 : ℝ) 0.703,
    (∀ i, bPowers 3 0.402 0.19598 c i ≤ -0.00048) ∧
    (∀ i, commonPowers 3 0.402 0.19598 0.39 (interp 0.38 0.703 0.441 0.178 c) (interp 0.38 0.703 0.742 0.598 c) c i ≤ -0.00048) ∧
    (∀ i, midPowers 3 0.402 0.19598 (interp 0.38 0.703 0.441 0.178 c) c i ≤ -0.00048) ∧
    (∀ i, gradPowers 3 0.402 0.19598 (interp 0.38 0.703 0.441 0.178 c) (interp 0.38 0.703 0.742 0.598 c) c i ≤ -0.00048) ∧
    (∀ i, clipPowers 3 0.402 0.19598 (interp 0.38 0.703 0.441 0.178 c) c i ≤ -0.00048) := by
  rintro c ⟨h0, h1⟩
  have hz2 := min_le_right (451 / 250 * c) (2 / 3 * (1 - 451 / 500 * c))
  have hz1' := min_le_left (451 / 250 * c) (2 / 3 * (1 - 451 / 500 * c))
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
    simp only [bPowers, commonPowers, midPowers, gradPowers, clipPowers, zExp, interp, uExp, vExp,
      wExp, alpha, rho, eta, theta, beta, xStar] <;> norm_num <;> nlinarith

/-- d = 3, column [c₁,c₂]; q = ac (l.8506), m₀ = .598 (l.1841). -/
theorem d3_third_range : ∀ c ∈ Set.Icc (0.703 : ℝ) 0.915,
    (∀ i, commonPowers 3 0.402 0.19598 0.39 (0.19598 * c) 0.598 c i ≤ -0.00037) ∧
    (∀ i, finePowers 3 0.402 0.19598 c i ≤ -0.00037) := by
  rintro c ⟨h0, h1⟩
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
    simp [commonPowers, finePowers, vExp, alpha, rho, theta, beta] <;> norm_num <;> nlinarith

/-- d = 4, column [0,c₀] of the table at l.8574-8577. -/
theorem d4_first_range : ∀ c ∈ Set.Icc (0 : ℝ) 0.338,
    (∀ i, bPowers 4 0.455 0.08998 c i ≤ -0.00038) ∧ basePower 4 0.455 0.08998 c ≤ -0.00038 := by
  rintro c ⟨h0, h1⟩
  have hz1 := min_le_left (191 / 100 * c) (2 / 3 * (1 - 291 / 200 * c))
  have hz2 := min_le_right (191 / 100 * c) (2 / 3 * (1 - 291 / 200 * c))
  have hz1' := min_le_left (191 / 100 * c) (2 / 3 * (1 - 291 / 200 * c))
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp only [bPowers, zExp, beta, alpha, theta, xStar] <;>
      norm_num <;>
      rcases le_total c (0.2315) with hc | hc <;> nlinarith
  · simp [basePower, theta, alpha, xStar]; norm_num; nlinarith

/-- d = 4, column [c₀,c₁]; η_* = 1/2 (l.2148). -/
theorem d4_second_range : ∀ c ∈ Set.Icc (0.338 : ℝ) 0.58,
    (∀ i, bPowers 4 0.455 0.08998 c i ≤ -0.00042) ∧
    (∀ i, commonPowers 4 0.455 0.08998 0.5 (interp 0.338 0.58 0.24 0.05265 c) (interp 0.338 0.58 0.489 0.3754 c) c i ≤ -0.00042) ∧
    (∀ i, midPowers 4 0.455 0.08998 (interp 0.338 0.58 0.24 0.05265 c) c i ≤ -0.00042) ∧
    (∀ i, gradPowers 4 0.455 0.08998 (interp 0.338 0.58 0.24 0.05265 c) (interp 0.338 0.58 0.489 0.3754 c) c i ≤ -0.00042) ∧
    (∀ i, clipPowers 4 0.455 0.08998 (interp 0.338 0.58 0.24 0.05265 c) c i ≤ -0.00042) := by
  rintro c ⟨h0, h1⟩
  have hz2 := min_le_right (191 / 100 * c) (2 / 3 * (1 - 291 / 200 * c))
  have hz1' := min_le_left (191 / 100 * c) (2 / 3 * (1 - 291 / 200 * c))
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
    simp only [bPowers, commonPowers, midPowers, gradPowers, clipPowers, zExp, interp, uExp, vExp,
      wExp, alpha, rho, eta, theta, beta, xStar] <;> norm_num <;> nlinarith

/-- d = 4, column [c₁,c₂]; q = ac, m₀ = .3754 (l.1842). -/
theorem d4_third_range : ∀ c ∈ Set.Icc (0.58 : ℝ) 0.65,
    (∀ i, commonPowers 4 0.455 0.08998 0.5 (0.08998 * c) 0.3754 c i ≤ -0.00046) ∧
    (∀ i, finePowers 4 0.455 0.08998 c i ≤ -0.00046) := by
  rintro c ⟨h0, h1⟩
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
    simp [commonPowers, finePowers, vExp, alpha, rho, theta, beta] <;> norm_num <;> nlinarith


end KineticRiesz.Exponents
