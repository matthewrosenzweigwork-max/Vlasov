module

public import KineticRiesz.Exponents.Defs

/-!
# d = 5 (l.1192, 1197, 1844, 2148, 8602-8622)

Witnesses x₀ = 1/1000, γ = x/40. CHECKED-HELPER candidate; not an anchor.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Exponents

theorem d5_common (x c : ℝ) (hx : 0 < x) (hx0 : x < 1/1000) (hc0 : 1/3 ≤ c) (hc1 : c ≤ 1/2) :
    ∀ i, commonPowers 5 (1 / 2 - x) x (1 / 2) (interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c) (interp (1 / 3) (1 / 2) (1 / 3) (1 / 4) c) c i ≤ -(x/40) := by
  have h1 := mul_nonneg hx.le (sub_nonneg.2 hc0)
  have h2 := mul_nonneg hx.le (sub_nonneg.2 hc1)
  have h3 := mul_nonneg (sub_nonneg.2 hx0.le) (sub_nonneg.2 hc0)
  have h4 := mul_nonneg (sub_nonneg.2 hx0.le) (sub_nonneg.2 hc1)
  have h5 := mul_pos hx hx
  have h6 := mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.2 hc1)
  have h7 := mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.2 hc0)
  have h8 := mul_nonneg (mul_nonneg hx.le (sub_nonneg.2 hx0.le)) (sub_nonneg.2 hc1)
  have h11 := mul_nonneg (mul_nonneg hx.le hx.le) hx.le
  intro i; fin_cases i <;>
    simp [commonPowers, interp, uExp, vExp, wExp, xStar, theta, alpha, rho, eta] <;> norm_num <;> nlinarith

theorem d5_mid (x c : ℝ) (hx : 0 < x) (hx0 : x < 1/1000) (hc0 : 1/3 ≤ c) (hc1 : c ≤ 1/2) :
    ∀ i, midPowers 5 (1 / 2 - x) x (interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c) c i ≤ -(x/40) := by
  have h1 := mul_nonneg hx.le (sub_nonneg.2 hc0)
  have h2 := mul_nonneg hx.le (sub_nonneg.2 hc1)
  have h3 := mul_nonneg (sub_nonneg.2 hx0.le) (sub_nonneg.2 hc0)
  have h4 := mul_nonneg (sub_nonneg.2 hx0.le) (sub_nonneg.2 hc1)
  have h5 := mul_pos hx hx
  have h6 := mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.2 hc1)
  have h7 := mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.2 hc0)
  have h8 := mul_nonneg (mul_nonneg hx.le (sub_nonneg.2 hx0.le)) (sub_nonneg.2 hc1)
  have h11 := mul_nonneg (mul_nonneg hx.le hx.le) hx.le
  intro i; fin_cases i <;>
    simp [midPowers, interp, uExp, vExp, wExp, xStar, theta, alpha, rho, eta] <;> norm_num <;> nlinarith

theorem d5_grad (x c : ℝ) (hx : 0 < x) (hx0 : x < 1/1000) (hc0 : 1/3 ≤ c) (hc1 : c ≤ 1/2) :
    ∀ i, gradPowers 5 (1 / 2 - x) x (interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c) (interp (1 / 3) (1 / 2) (1 / 3) (1 / 4) c) c i ≤ -(x/40) := by
  have h1 := mul_nonneg hx.le (sub_nonneg.2 hc0)
  have h2 := mul_nonneg hx.le (sub_nonneg.2 hc1)
  have h3 := mul_nonneg (sub_nonneg.2 hx0.le) (sub_nonneg.2 hc0)
  have h4 := mul_nonneg (sub_nonneg.2 hx0.le) (sub_nonneg.2 hc1)
  have h5 := mul_pos hx hx
  have h6 := mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.2 hc1)
  have h7 := mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.2 hc0)
  have h8 := mul_nonneg (mul_nonneg hx.le (sub_nonneg.2 hx0.le)) (sub_nonneg.2 hc1)
  have h11 := mul_nonneg (mul_nonneg hx.le hx.le) hx.le
  intro i; fin_cases i <;>
    simp [gradPowers, interp, uExp, vExp, wExp, xStar, theta, alpha, rho, eta] <;> norm_num <;> nlinarith

theorem d5_clip (x c : ℝ) (hx : 0 < x) (hx0 : x < 1/1000) (hc0 : 1/3 ≤ c) (hc1 : c ≤ 1/2) :
    ∀ i, clipPowers 5 (1 / 2 - x) x (interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c) c i ≤ -(x/40) := by
  have h1 := mul_nonneg hx.le (sub_nonneg.2 hc0)
  have h2 := mul_nonneg hx.le (sub_nonneg.2 hc1)
  have h3 := mul_nonneg (sub_nonneg.2 hx0.le) (sub_nonneg.2 hc0)
  have h4 := mul_nonneg (sub_nonneg.2 hx0.le) (sub_nonneg.2 hc1)
  have h5 := mul_pos hx hx
  have h6 := mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.2 hc1)
  have h7 := mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.2 hc0)
  have h8 := mul_nonneg (mul_nonneg hx.le (sub_nonneg.2 hx0.le)) (sub_nonneg.2 hc1)
  have h11 := mul_nonneg (mul_nonneg hx.le hx.le) hx.le
  intro i; fin_cases i <;>
    simp [clipPowers, interp, uExp, vExp, wExp, xStar, theta, alpha, rho, eta] <;> norm_num <;> nlinarith

theorem d5_b2 (x c : ℝ) (hx : 0 < x) (hx0 : x < 1/1000) (hc0 : 1/3 ≤ c) (hc1 : c ≤ 1/2) :
    ∀ i, bPowers 5 (1 / 2 - x) x c i ≤ -(x/40) := by
  have h1 := mul_nonneg hx.le (sub_nonneg.2 hc0)
  have h2 := mul_nonneg hx.le (sub_nonneg.2 hc1)
  have h3 := mul_nonneg (sub_nonneg.2 hx0.le) (sub_nonneg.2 hc0)
  have h4 := mul_nonneg (sub_nonneg.2 hx0.le) (sub_nonneg.2 hc1)
  have h5 := mul_pos hx hx
  have h6 := mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.2 hc1)
  have h7 := mul_nonneg (mul_nonneg hx.le hx.le) (sub_nonneg.2 hc0)
  have h8 := mul_nonneg (mul_nonneg hx.le (sub_nonneg.2 hx0.le)) (sub_nonneg.2 hc1)
  have h11 := mul_nonneg (mul_nonneg hx.le hx.le) hx.le
  have hz2 : zExp 5 (1/2 - x) c ≤ 2 / 3 * (1 - (alpha 5 (1/2 - x) - 1) * c) := min_le_right _ _
  simp only [alpha] at hz2; push_cast at hz2
  have h9 := mul_le_mul_of_nonneg_left hz2 hx.le
  have h10 := mul_le_mul_of_nonneg_left hz2 (mul_nonneg hx.le hx.le)
  simp only [bPowers]
  generalize zExp 5 (1/2 - x) c = z at hz2 h9 h10 ⊢
  intro i; fin_cases i <;> simp [xStar, theta, alpha] <;> norm_num at hz2 h9 h10 ⊢ <;> nlinarith


theorem d5_exponents : ∃ x₀ > 0, ∀ x : ℝ, 0 < x → x < x₀ →
    (0 < x ∧ x < 2 * xStar (1 / 2 - x) ∧ 0 < rho 5 (1 / 2 - x) - 1 + 2 * x ∧
      1 < 1 / 2 * rho 5 (1 / 2 - x) ∧ 1 / 2 * (alpha 5 (1 / 2 - x) - 1) < 1 ∧
      (2 * alpha 5 (1 / 2 - x) + 1) / 5 < 2 - 1 / 2) ∧
    ∃ γ > 0,
      (∀ c ∈ Set.Icc (0 : ℝ) (1 / 3),
        (∀ i, bPowers 5 (1 / 2 - x) x c i ≤ -γ) ∧ basePower 5 (1 / 2 - x) x c ≤ -γ) ∧
      (∀ c ∈ Set.Icc (1 / 3 : ℝ) (1 / 2),
        (∀ i, bPowers 5 (1 / 2 - x) x c i ≤ -γ) ∧
        (∀ i, commonPowers 5 (1 / 2 - x) x (1 / 2) (interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c)
            (interp (1 / 3) (1 / 2) (1 / 3) (1 / 4) c) c i ≤ -γ) ∧
        (∀ i, midPowers 5 (1 / 2 - x) x (interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c) c i ≤ -γ) ∧
        (∀ i, gradPowers 5 (1 / 2 - x) x (interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c)
            (interp (1 / 3) (1 / 2) (1 / 3) (1 / 4) c) c i ≤ -γ) ∧
        (∀ i, clipPowers 5 (1 / 2 - x) x (interp (1 / 3) (1 / 2) (1 / 4 + x / 3) (0.6 * x) c) c i ≤ -γ))
    := by
  refine ⟨1/1000, by norm_num, fun x hx hx0 => ⟨?_, x/40, by positivity, ?_, ?_⟩⟩
  · simp only [xStar, rho, alpha]; push_cast
    refine ⟨hx, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro c ⟨hc0, hc1⟩
    have hz1 : zExp 5 (1/2 - x) c ≤ beta (1/2 - x) * c := min_le_left _ _
    have hz2 : zExp 5 (1/2 - x) c ≤ 2 / 3 * (1 - (alpha 5 (1/2 - x) - 1) * c) := min_le_right _ _
    simp only [beta, alpha] at hz1 hz2; push_cast at hz1 hz2
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;>
        simp only [bPowers, xStar, theta, alpha, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons] <;>
        generalize zExp 5 (1/2 - x) c = z at hz1 hz2 ⊢ <;> push_cast <;>
        rcases le_total c (1/5) with hc | hc <;>
        nlinarith [mul_le_mul_of_nonneg_left hz1 hx.le, mul_le_mul_of_nonneg_left hz2 hx.le,
          mul_nonneg hx.le hc0, mul_nonneg hx.le (sub_nonneg.2 hc), mul_nonneg hx.le (sub_nonneg.2 hc1),
          mul_nonneg (sub_nonneg.2 hx0.le) hc0, mul_pos hx hx, mul_nonneg (mul_nonneg hx.le hx.le) hc0]
    · simp only [basePower, xStar, theta, alpha, show ¬ ((5:ℕ) = 3) by norm_num, ↓reduceIte]; push_cast
      nlinarith [mul_nonneg hx.le hc0, mul_nonneg hx.le (sub_nonneg.2 hc1), mul_pos hx hx,
        mul_nonneg (mul_nonneg hx.le hx.le) hc0, mul_nonneg (sub_nonneg.2 hx0.le) (sub_nonneg.2 hc1)]
  · rintro c ⟨hc0, hc1⟩
    exact ⟨d5_b2 x c hx hx0 hc0 hc1, d5_common x c hx hx0 hc0 hc1, d5_mid x c hx hx0 hc0 hc1,
      d5_grad x c hx hx0 hc0 hc1, d5_clip x c hx hx0 hc0 hc1⟩

end KineticRiesz.Exponents
