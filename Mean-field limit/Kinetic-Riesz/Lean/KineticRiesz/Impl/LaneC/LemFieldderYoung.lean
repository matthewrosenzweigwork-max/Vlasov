module

public import KineticRiesz.Exponents.Defs
public import KineticRiesz.Frozen.LaneC.Sec2.EtaStar

/-!
# lem:fieldder, node app:A#young: eq:young and the exponents `p₀, p, p₁, p₂` (l.2285, 2341-2363)

Consumer: lem:fieldder, the colored-sum step (l.2318-2374): the two bounds `H²N^{1/p₀-1-η}`,
`H²N^{1/p₀+1/p-2}` are `≤ H²N^{-η_*}`, and the Young exponent `1/p₁ = 1 + 1/p₂ - 1/p₀` lies in
`(α/d, 1)`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2

/-- eq:young (l.2343-2345, l.8534): `(2α+1)/d < 2 - η_*` for the three rows `d = 3, 4, 5`. -/
theorem eq_young {d : ℕ} {e₂ xs ε e a c₀ c₁ c₂ : ℝ} (hd35 : 3 ≤ d ∧ d ≤ 5)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) (hxs : d = 5 → 0 < xs ∧ xs < 1 / 4) :
    (2 * alpha d e + 1) / d < 2 - etaStar d ∧ 1 - etaStar d < (alpha d e + 1) / d ∧
      1 / 2 < alpha d e / d ∧
      (alpha d e + 1) / d + (2 - etaStar d - (2 * alpha d e + 1) / d) / 4 < 1 := by
  obtain ⟨hd3, hd5⟩ := hd35
  rcases hrow with ⟨h, -⟩ | ⟨h, he, -⟩ | ⟨h, he, -⟩ | ⟨h, he, -⟩ | ⟨h, -⟩
  · omega
  · subst h; subst he; simp only [alpha, etaStar]; norm_num
  · subst h; subst he; simp only [alpha, etaStar]; norm_num
  · subst h; subst he
    obtain ⟨h0, h1⟩ := hxs rfl
    simp only [alpha, etaStar]; norm_num
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · omega

/-- The exponent choice of l.2285 and l.2341-2342 ("`p₀, p` sufficiently close to their upper
endpoints"), from eq:young. -/
theorem young_exponents {d : ℕ} {e₂ xs ε e a c₀ c₁ c₂ : ℝ} (hd35 : 3 ≤ d ∧ d ≤ 5)
    (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂) (hxs : d = 5 → 0 < xs ∧ xs < 1 / 4) :
    ∃ p₀ p : ℝ, 1 < p₀ ∧ p₀ < p ∧ p < 2 ∧ p₀ < d / (alpha d e + 1) ∧ p < d / alpha d e ∧
      1 / p₀ + 1 / p - 2 ≤ -etaStar d ∧ 1 / p₀ - 1 - eta d e ≤ -etaStar d ∧
      alpha d e / d < 1 + (1 - etaStar d) - 1 / p₀ ∧ 1 + (1 - etaStar d) - 1 / p₀ < 1 := by
  obtain ⟨hy, h1, h2, h3⟩ := eq_young hd35 hrow hxs
  have hd0 : (0 : ℝ) < d := by have := hd35.1; positivity
  set A := alpha d e / d with hA
  set g := 2 - etaStar d - (2 * alpha d e + 1) / d with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  have hsplit : (2 * alpha d e + 1) / d = 2 * A + 1 / d := by rw [hA]; field_simp
  have hsplit' : (alpha d e + 1) / d = A + 1 / d := by rw [hA]; field_simp
  have heta : eta d e = 1 - A := by
    simp only [eta, rho, hA]; field_simp
  rw [hsplit'] at h1 h3
  rw [hsplit] at hg
  have hdi : 0 < 1 / (d : ℝ) := by positivity
  set q₀ := A + 1 / d + g / 4 with hq₀
  set q := A + g / 4 with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq₀0 : 0 < q₀ := by rw [hq₀]; linarith
  refine ⟨1 / q₀, 1 / q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hq₀0]; linarith
  · exact one_div_lt_one_div_of_lt hq0 (by rw [hq₀, hq]; linarith)
  · rw [div_lt_iff₀ hq0]; linarith
  · have hα : 0 < alpha d e := by
      have : 0 < A := by linarith
      rw [hA] at this; exact (div_pos_iff_of_pos_right hd0).1 this
    rw [hA] at hq₀
    have : alpha d e / d + 1 / d < q₀ := by rw [hq₀]; linarith
    rw [div_lt_div_iff₀ hq₀0 (by linarith : (0 : ℝ) < alpha d e + 1)]
    have e1 : (alpha d e + 1) = (alpha d e / d + 1 / d) * d := by field_simp
    rw [e1]; nlinarith
  · have hα : 0 < alpha d e := by
      have : 0 < A := by linarith
      rw [hA] at this; exact (div_pos_iff_of_pos_right hd0).1 this
    rw [div_lt_div_iff₀ hq0 hα]
    have e1 : alpha d e = A * d := by rw [hA]; field_simp
    rw [e1, hq]; nlinarith
  · rw [one_div_one_div, one_div_one_div, hq₀, hq]; linarith
  · rw [one_div_one_div, hq₀, heta]; linarith
  · rw [one_div_one_div, hq₀]; linarith
  · rw [one_div_one_div, hq₀]; linarith

end KineticRiesz.Impl.LaneC.LemFieldderAux
