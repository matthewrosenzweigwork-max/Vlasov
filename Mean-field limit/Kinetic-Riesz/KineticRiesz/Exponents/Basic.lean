module

public import KineticRiesz.Exponents.Defs

/-!
# Elementary exponent facts (App. A, eq:range endpoints, row conditions)

CHECKED-HELPER candidates (statement-audited by lane G; v2 corrections applied). Not anchors.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Exponents

/-- l.8476: `.3095 < 5 - √22 < .3096`. -/
theorem five_sub_sqrt22_bounds : (0.3095 : ℝ) < 5 - Real.sqrt 22 ∧ 5 - Real.sqrt 22 < 0.3096 := by
  have h1 : Real.sqrt 22 < 4.6905 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : (4.6904:ℝ) < Real.sqrt 22 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor <;> linarith

/-- Comparison of the d = 2 bounds of thm:main (l.243) and th:main (l.446): `1/4 < 5 - √22`. -/
theorem quarter_lt_five_sub_sqrt22 : (1 / 4 : ℝ) < 5 - Real.sqrt 22 := by
  have h1 : Real.sqrt 22 < 4.75 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Increase of the exponent (l.1136, l.1198-1199): for `0 < t = |y| ≤ 1`, `t^(-1-s-j) ≤ t^(-1-s'-j)` when `s ≤ s'`. -/
theorem kernel_bound_monotone {s s' t : ℝ} (j : ℝ) (hs : s ≤ s') (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ (-1 - s - j) ≤ t ^ (-1 - s' - j) :=
  Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)

/-- l.8460-8461: second line of eq:basepowers at `c = 1/ρ`, `ε = 0` for d = 2. -/
theorem d2_basePower_at_top (e : ℝ) (he1 : e < 1) :
    basePower 2 e (2 * xStar e) (1 / rho 2 e) = (e ^ 2 - 10 * e + 3) / (2 * (e - 1)) := by
  have hr : rho 2 e = 1 - e := by rw [rho, alpha]; push_cast; ring
  have ht : theta 2 e = (1 + e) / 2 := by rw [theta, alpha]; push_cast; ring
  have h1 : (1:ℝ) - e ≠ 0 := by linarith
  have h2 : e - 1 ≠ 0 := by linarith
  rw [basePower]; simp only [show ¬ ((2:ℕ) = 3) by norm_num, ↓reduceIte]; rw [hr, ht, xStar]
  field_simp
  ring

/-- Row conditions (l.8429-8430), eq:young (l.2343-2345, l.8534) and `2 - 5θ/2 > 0` (l.8442) for d = 3, 4. -/
theorem d34_row_conditions :
    (0 < (0.19598 : ℝ) ∧ (0.19598 : ℝ) < 2 * xStar 0.402 ∧ 0 < rho 3 0.402 - 1 + 2 * 0.19598 ∧
      1 < 0.915 * rho 3 0.402 ∧ 0.915 * (alpha 3 0.402 - 1) < 1 ∧
      (2 * alpha 3 0.402 + 1) / 3 < 2 - 0.39 ∧ 0 < 2 - 5 * theta 3 0.402 / 2) ∧
    (0 < (0.08998 : ℝ) ∧ (0.08998 : ℝ) < 2 * xStar 0.455 ∧ 0 < rho 4 0.455 - 1 + 2 * 0.08998 ∧
      1 < 0.65 * rho 4 0.455 ∧ 0.65 * (alpha 4 0.455 - 1) < 1 ∧
      (2 * alpha 4 0.455 + 1) / 4 < 2 - 1 / 2 ∧ 0 < 2 - 5 * theta 4 0.455 / 2) := by
  norm_num [xStar, rho, alpha, theta]

/-- eq:range column d = 3 (l.241-246) against the enlarged exponent `α - 1` (l.1137, l.1189). -/
theorem range_d3 (s : ℝ) (hs : s ≤ 0.902) : s ≤ alpha 3 0.402 - 1 := by
  norm_num [alpha]; linarith

/-- eq:range column d = 4 against `α - 1` (l.1190). -/
theorem range_d4 (s : ℝ) (hs : s ≤ 1.455) : s ≤ alpha 4 0.455 - 1 := by
  norm_num [alpha]; linarith

/-- eq:range column d = 2: an admissible `e` arbitrarily close to `5 - √22` with `s ≤ e` (l.1196). -/
theorem range_d2 (s : ℝ) (hs : s < 5 - Real.sqrt 22) (e₀ : ℝ) (he₀ : e₀ < 5 - Real.sqrt 22) :
    ∃ e, e₀ < e ∧ e < 5 - Real.sqrt 22 ∧ s ≤ alpha 2 e - 1 := by
  refine ⟨max s ((e₀ + (5 - Real.sqrt 22)) / 2), ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  · exact max_lt hs (by linarith)
  · norm_num [alpha]

/-- Cross-lane (lane E), l.3598-3602. -/
theorem tagged_exponent_identity (d : ℕ) (hd : 0 < d) (e : ℝ) :
    (3 - 4 * alpha d e / d) * rho d e - alpha d e / d + (1 - 2 * e) * (1 + alpha d e / d)
      = 1 + (d : ℝ) / 2 - 6 * e + 2 * e ^ 2 / d := by
  have : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [alpha, rho]; field_simp; ring

/-- Cross-lane (lane E), l.3604-3605. -/
theorem tagged_exponent_pos (d : ℕ) (e : ℝ)
    (h : (d = 2 ∧ e ≤ 0.31) ∨ (d = 3 ∧ e ≤ 0.402) ∨ (d = 4 ∧ e ≤ 0.455) ∨ (5 ≤ d ∧ e < 1 / 2)) :
    0 < 1 + (d : ℝ) / 2 - 6 * e + 2 * e ^ 2 / d := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hd, h⟩
  · norm_num; nlinarith
  · norm_num; nlinarith
  · norm_num; nlinarith
  · have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
    have : 0 ≤ 2 * e ^ 2 / d := by positivity
    linarith

/-- v2 (link to `basePower`): l.8492-8496, the largest power of eq:basepowers for d ≥ 6 at
`x_* = ε = 0` (so `e = 1/2`, `a = 0`, `c = c₀ = 1/ρ`). -/
theorem dge6_basePower_identity (d : ℕ) (hd : 6 ≤ d) :
    basePower d (1 / 2) 0 (1 / rho d (1 / 2))
      = -(1 : ℝ) / 2 + 3 / (2 * d) + ((d : ℝ) + 1) / (d * ((d : ℝ) - 1)) ∧
    -(1 : ℝ) / 2 + 3 / (2 * d) + ((d : ℝ) + 1) / (d * ((d : ℝ) - 1))
      = (-(d : ℝ) ^ 2 + 6 * d - 1) / (2 * d * ((d : ℝ) - 1)) ∧
    (-(d : ℝ) ^ 2 + 6 * d - 1) / (2 * d * ((d : ℝ) - 1)) < 0 := by
  have hd' : (6:ℝ) ≤ d := by exact_mod_cast hd
  have hd3 : d ≠ 3 := by omega
  have h1 : (d:ℝ) - 1 ≠ 0 := by linarith
  have h0 : (d:ℝ) ≠ 0 := by linarith
  have hr : rho d (1 / 2) = ((d:ℝ) - 1) / 2 := by rw [rho, alpha]; ring
  have ht : theta d (1 / 2) = ((d:ℝ) + 1) / (2 * d) := by rw [theta, alpha]; field_simp
  refine ⟨?_, by field_simp; ring, ?_⟩
  · rw [basePower]
    simp only [hd3, ↓reduceIte]
    rw [ht, hr]
    field_simp
    ring
  · apply div_neg_of_neg_of_pos <;> nlinarith

/-- v2 (unused `5 ≤ d` removed): eq:range column d ≥ 5 against `α - 1 = (d-1)/2 - x_*` (l.1192-1193,
l.1197). -/
theorem range_dge5 (d : ℕ) (s : ℝ) (hs : s < ((d : ℝ) - 1) / 2) (x₀ : ℝ) (hx₀ : 0 < x₀) :
    ∃ x, 0 < x ∧ x < x₀ ∧ s ≤ alpha d (1 / 2 - x) - 1 := by
  refine ⟨min (x₀ / 2) ((((d:ℝ) - 1) / 2 - s) / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  have := min_le_right (x₀ / 2) ((((d:ℝ) - 1) / 2 - s) / 2)
  simp only [alpha]; linarith

/-- v2 (new): `2 - 5θ/2 > 0` (l.8442) for d = 2 on eq:range. -/
theorem d2_theta_corner (e : ℝ) (he : e < 5 - Real.sqrt 22) : 0 < 2 - 5 * theta 2 e / 2 := by
  have h2 : (4.6904:ℝ) < Real.sqrt 22 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ht : theta 2 e = (1 + e) / 2 := by rw [theta, alpha]; push_cast; ring
  rw [ht]; linarith

/-- v2 (new): `2 - 5θ/2 > 0` (l.8442) for d = 5, `e = 1/2 - x_*`, `x_* > 0`. -/
theorem d5_theta_corner (x : ℝ) (hx : 0 < x) : 0 < 2 - 5 * theta 5 (1 / 2 - x) / 2 := by
  have ht : theta 5 (1 / 2 - x) = (3 - x) / 5 := by rw [theta, alpha]; push_cast; ring
  rw [ht]; linarith

/-- v2 (new): `2 - 5θ/2 > 0` (l.8442) for d ≥ 6, `e = 1/2 - x_*`, `x_* > 0`. -/
theorem dge6_theta_corner (d : ℕ) (hd : 6 ≤ d) (x : ℝ) (hx : 0 < x) :
    0 < 2 - 5 * theta d (1 / 2 - x) / 2 := by
  have hd' : (6:ℝ) ≤ d := by exact_mod_cast hd
  have ht : theta d (1 / 2 - x) * d = d / 2 + 1 / 2 - x := by
    rw [theta, alpha]; field_simp; ring
  nlinarith

end KineticRiesz.Exponents
