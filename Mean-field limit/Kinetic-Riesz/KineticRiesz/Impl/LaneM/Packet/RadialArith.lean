module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# lem:packet item S-A5 (`radial_arith`), lane M

For `σ > 0` with `σ ≥ s + 2 - d` and `k ∈ {1, 2}`, there is `C` (depending on `d, s, σ, k`) with
`1 + r^(d-s-k) + ∫_{r}^{1} v^(d-s-1-k) dv ≤ C r^(-σ)` for all `0 < r ≤ 1`.
For `k = 2` this is the source display `1 + r^(d-s-2) + ∫_r^1 v^(d-s-3) dv ≤ C_σ r^(-σ)` (l.7571-7577);
for `k = 1` it is the analogous bound from the general-`k` display of the same passage.

Proof. The exponent `p = d-s-1-k` satisfies `-σ ≤ p + 1` (because `k ≤ 2` and `σ ≥ s + 2 - d`). The
three cases `p < -1`, `p = -1`, `p > -1` give the integral bound `c r^(-σ)` with `c` independent of `r`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneM.Packet

/-- For `0 < r ≤ 1` and `-σ ≤ q`, `r^q ≤ r^(-σ)`. -/
theorem rpow_le_neg_sigma {r σ q : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hq : -σ ≤ q) :
    r ^ q ≤ r ^ (-σ) :=
  Real.rpow_le_rpow_of_exponent_ge hr hr1 hq

/-- For `0 < σ` and `0 < r ≤ 1`, `1 ≤ r^(-σ)`. -/
theorem one_le_rpow_neg {r σ : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hr1 : r ≤ 1) :
    1 ≤ r ^ (-σ) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith)

/-- Interval integral of a power with exponent `p`, where `-σ ≤ p + 1`: a constant `c`, independent
of `r`, bounds `∫_r^1 v^p dv` by `c r^(-σ)` for all `0 < r ≤ 1`. -/
theorem integral_rpow_le {σ p : ℝ} (hσ : 0 < σ) (hp : -σ ≤ p + 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∫ v in r..1, v ^ p ≤ c * r ^ (-σ) := by
  rcases lt_trichotomy p (-1) with hlt | heq | hgt
  · -- `p < -1`: the integral is `(1 - r^(p+1)) / (p+1) = (1/(-(p+1))) (r^(p+1) - 1)`
    have hq : p + 1 < 0 := by linarith
    refine ⟨1 / (-(p + 1)), div_nonneg zero_le_one (by linarith), fun r hr hr1 => ?_⟩
    have h0 : (0 : ℝ) ∉ Set.uIcc r 1 := by
      rw [Set.uIcc_of_le hr1]
      intro h
      linarith [h.1]
    rw [integral_rpow (Or.inr ⟨hlt.ne, h0⟩), Real.one_rpow]
    have hX : r ^ (p + 1) ≤ r ^ (-σ) := rpow_le_neg_sigma hr hr1 hp
    have hY : 0 ≤ r ^ (-σ) := Real.rpow_nonneg hr.le _
    have e : (1 - r ^ (p + 1)) / (p + 1) = 1 / (-(p + 1)) * (r ^ (p + 1) - 1) := by
      rw [one_div, inv_neg, div_eq_mul_inv]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one (by linarith))
  · -- `p = -1`: the integral is `log (1/r)` and `log x ≤ x^σ / σ`
    refine ⟨1 / σ, div_nonneg zero_le_one hσ.le, fun r hr hr1 => ?_⟩
    have hv : ∫ v in r..1, v ^ p = Real.log (1 / r) := by
      rw [heq]
      simp only [Real.rpow_neg_one]
      exact integral_inv_of_pos hr one_pos
    rw [hv]
    have hlog : Real.log (1 / r) ≤ (1 / r) ^ σ / σ :=
      Real.log_le_rpow_div (div_nonneg zero_le_one hr.le) hσ
    have e2 : (1 / r) ^ σ = r ^ (-σ) := by
      rw [one_div, Real.inv_rpow hr.le, Real.rpow_neg hr.le]
    rw [e2] at hlog
    have e3 : r ^ (-σ) / σ = 1 / σ * r ^ (-σ) := by ring
    linarith [hlog, e3]
  · -- `p > -1`: the integral is `(1 - r^(p+1)) / (p+1) ≤ (1/(p+1)) r^(-σ)`
    have hq : 0 < p + 1 := by linarith
    refine ⟨1 / (p + 1), div_nonneg zero_le_one hq.le, fun r hr hr1 => ?_⟩
    have h0 : (0 : ℝ) ∉ Set.uIcc r 1 := by
      rw [Set.uIcc_of_le hr1]
      intro h
      linarith [h.1]
    rw [integral_rpow (Or.inl hgt), Real.one_rpow]
    have hY : 1 ≤ r ^ (-σ) := one_le_rpow_neg hσ hr hr1
    have hX : 0 ≤ r ^ (p + 1) := Real.rpow_nonneg hr.le _
    have e : (1 - r ^ (p + 1)) / (p + 1) = 1 / (p + 1) * (1 - r ^ (p + 1)) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one hq.le)

/-- `eq:radial` of S-A5: for `σ > 0`, `σ ≥ s + 2 - d` and `k ∈ {1, 2}`, the outer radial sum
`1 + r^(d-s-k) + ∫_r^1 v^(d-s-1-k) dv` is `≤ C r^(-σ)` on `0 < r ≤ 1`. -/
theorem radial_arith {d : ℕ} {s σ : ℝ} (hσ : 0 < σ) (hσs : s + 2 - d ≤ σ) {k : ℕ}
    (hk : k = 1 ∨ k = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      1 + r ^ ((d : ℝ) - s - k) + ∫ v in r..1, v ^ ((d : ℝ) - s - 1 - k) ≤ C * r ^ (-σ) := by
  have hk2 : (k : ℝ) ≤ 2 := by
    rcases hk with h | h <;> rw [h] <;> norm_num
  have hexp : -σ ≤ (d : ℝ) - s - k := by linarith
  obtain ⟨c, hc0, hc⟩ := integral_rpow_le (p := (d : ℝ) - s - 1 - k) hσ (by linarith)
  refine ⟨2 + c, by linarith, fun r hr hr1 => ?_⟩
  have h1 : 1 ≤ r ^ (-σ) := one_le_rpow_neg hσ hr hr1
  have h2 : r ^ ((d : ℝ) - s - k) ≤ r ^ (-σ) := rpow_le_neg_sigma hr hr1 hexp
  have h3 := hc r hr hr1
  have e : (2 + c) * r ^ (-σ) = r ^ (-σ) + r ^ (-σ) + c * r ^ (-σ) := by ring
  rw [e]
  linarith

end KineticRiesz.Impl.LaneM.Packet

end
