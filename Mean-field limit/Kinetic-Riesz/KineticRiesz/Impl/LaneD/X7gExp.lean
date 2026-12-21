module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# X7g arithmetic nodes GP.4a, IC.8a, IC.9a (source l.8836-8866, l.9073-9097, l.9150-9158)

The exponent facts that the manuscript states for every dimension (eq:globalP and eq:inversecube).
`source/checks` only samples them; here they are proved for all `d`.

* GP.4a `globalP_exponents`: `σ = s/(d-1)` satisfies `0 < σ < 1`, `(d+3)σ - 3 ≤ σ` and `-3 + 3σ < 0`
  when `0 < s ≤ 3(d-1)/(d+2)`, `d ≥ 3`.
* IC.8a `inversecube_boost_exponents`: the Hölder/HLS exponent identities, the boost identity eq:boost, and the
  two boosts `0 ↦ ≥ 17/9 ↦ ≥ 323/81` for every `d ≥ 4`.
* IC.9a `inversecube_closing_exponents`: `κ₀ = (d-3)/(d-1) < 1` and `d - (d+2+323/81) κ₀ < 1` for `d ≥ 4`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

/-- **GP.4a** (l.8836, l.8848-8866). -/
theorem globalP_exponents {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs0 : 0 < s)
    (hs : s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2)) :
    0 < s / ((d : ℝ) - 1) ∧ s / ((d : ℝ) - 1) < 1 ∧
      ((d : ℝ) + 3) * (s / ((d : ℝ) - 1)) - 3 ≤ s / ((d : ℝ) - 1) ∧
      -3 + 3 * (s / ((d : ℝ) - 1)) < 0 := by
  have hD : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hD1 : 0 < (d : ℝ) - 1 := by linarith
  have hD2 : 0 < (d : ℝ) + 2 := by linarith
  have hs' : s * ((d : ℝ) + 2) ≤ 3 * ((d : ℝ) - 1) := (le_div_iff₀ hD2).1 hs
  have hlt : s < (d : ℝ) - 1 := by nlinarith
  have h1 : s / ((d : ℝ) - 1) < 1 := (div_lt_one hD1).2 hlt
  refine ⟨div_pos hs0 hD1, h1, ?_, by linarith⟩
  have h2 : ((d : ℝ) + 2) * (s / ((d : ℝ) - 1)) ≤ 3 := by
    rw [mul_div_assoc', div_le_iff₀ hD1]
    linarith
  linarith

/-- **IC.8a** (l.9073-9097). -/
theorem inversecube_boost_exponents {d : ℕ} (hd : 4 ≤ d) :
    (1 - 3 * (3 / (d : ℝ)) / ((d : ℝ) + 3)) + (d : ℝ) / ((d : ℝ) + 3) + 3 / (d : ℝ) = 2 ∧
    (3 / (d : ℝ)) / (((d : ℝ) + 3) / (d : ℝ)) + (d : ℝ) / ((d : ℝ) + 3) = 1 ∧
    (∀ β : ℝ, -((-1 + ((d : ℝ) + 2) * (3 / (d : ℝ)) / ((d : ℝ) + 3)
        - (1 + ((d : ℝ) + 1) * β) / (3 * ((d : ℝ) + 3))) * (((d : ℝ) + 3) / (2 * (3 / (d : ℝ)))))
      = (3 * (d : ℝ) ^ 2 + (d : ℝ) - 18 + (d : ℝ) * ((d : ℝ) + 1) * β) / 18) ∧
    17 / 9 ≤ (3 * (d : ℝ) ^ 2 + (d : ℝ) - 18 + (d : ℝ) * ((d : ℝ) + 1) * 0) / 18 ∧
    ∀ β : ℝ, 17 / 9 ≤ β →
      323 / 81 ≤ (3 * (d : ℝ) ^ 2 + (d : ℝ) - 18 + (d : ℝ) * ((d : ℝ) + 1) * β) / 18 := by
  have hD : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (d : ℝ) ≠ 0 := by positivity
  have hD3 : (d : ℝ) + 3 ≠ 0 := by positivity
  refine ⟨?_, ?_, fun β => ?_, ?_, fun β hβ => ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 18)]
    nlinarith
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 18)]
    have h1 : (20 : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) := by nlinarith
    have h2 : (20 : ℝ) * (17 / 9) ≤ (d : ℝ) * ((d : ℝ) + 1) * β := by
      have : (0 : ℝ) ≤ 17 / 9 := by norm_num
      exact mul_le_mul h1 hβ this (by positivity)
    nlinarith

/-- **IC.9a** (l.9150-9158). -/
theorem inversecube_closing_exponents {d : ℕ} (hd : 4 ≤ d) :
    0 ≤ ((d : ℝ) - 3) / ((d : ℝ) - 1) ∧ ((d : ℝ) - 3) / ((d : ℝ) - 1) < 1 ∧
      (d : ℝ) - ((d : ℝ) + 2 + 323 / 81) * (((d : ℝ) - 3) / ((d : ℝ) - 1)) < 1 := by
  have hD : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hD1 : 0 < (d : ℝ) - 1 := by linarith
  refine ⟨div_nonneg (by linarith) hD1.le, (div_lt_one hD1).2 (by linarith), ?_⟩
  -- `(d+2+β)(d-3) > (d+5)(d-3) ≥ (d-1)^2`
  have key : ((d : ℝ) - 1) ^ 2 < ((d : ℝ) + 2 + 323 / 81) * ((d : ℝ) - 3) := by nlinarith
  rw [mul_div_assoc', sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hD1]
  nlinarith

end KineticRiesz.Impl.LaneD.X7g
