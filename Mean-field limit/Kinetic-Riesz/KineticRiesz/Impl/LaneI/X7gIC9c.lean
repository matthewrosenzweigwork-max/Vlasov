module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# X7g helper IC.9c: absorption of a logarithmic power inequality (QB proof node of IC.9/IC.10)

If `x ≥ 1` and `x ≤ C (1 + log (2 + x)) x^e` with `e < 1`, then `x` is bounded by a constant depending only on `(C, e)`.
Elementary real analysis (`log y ≤ y^ε / ε`); no dependence on IC.1. It is the numerical core of the passage from the closing inequality
IC.9 (exponent `< 1`, `exps_lt_one`) to the bound `Λ ≤ C'` of IC.10.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC9c

theorem absorb_log_pow {C e : ℝ} (he : e < 1) :
    ∃ C' : ℝ, ∀ x : ℝ, 1 ≤ x → x ≤ C * (1 + Real.log (2 + x)) * x ^ e → x ≤ C' := by
  obtain ⟨e', he'def⟩ : ∃ e' : ℝ, e' = max e 0 := ⟨_, rfl⟩
  have he' : e' < 1 := he'def ▸ max_lt he one_pos
  have he'0 : 0 ≤ e' := he'def ▸ le_max_right _ _
  have hee' : e ≤ e' := he'def ▸ le_max_left _ _
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 - e') / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 := by rw [hε]; linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |C| * (1 + 3 / ε) := ⟨_, rfl⟩
  refine ⟨K ^ ε⁻¹, fun x hx h => ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε0.le
  have hlog : Real.log (2 + x) ≤ 3 * x ^ ε / ε := by
    calc Real.log (2 + x) ≤ (2 + x) ^ ε / ε := Real.log_le_rpow_div (by linarith) hε0
      _ ≤ (3 * x) ^ ε / ε :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) (by linarith) hε0.le) hε0.le
      _ = 3 ^ ε * x ^ ε / ε := by rw [Real.mul_rpow (by norm_num) hx0.le]
      _ ≤ 3 * x ^ ε / ε := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) hε0.le
          calc (3 : ℝ) ^ ε ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
            _ = 3 := Real.rpow_one 3
  have hlog1 : 1 + Real.log (2 + x) ≤ (1 + 3 / ε) * x ^ ε := by
    calc 1 + Real.log (2 + x) ≤ x ^ ε + 3 * x ^ ε / ε := by linarith
      _ = (1 + 3 / ε) * x ^ ε := by field_simp
  have hlog0 : 0 ≤ 1 + Real.log (2 + x) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + x)
    linarith
  have hxe : x ^ e ≤ x ^ e' := Real.rpow_le_rpow_of_exponent_le hx hee'
  have hxe0 : 0 ≤ x ^ e := (Real.rpow_pos_of_pos hx0 e).le
  have hxe0' : 0 ≤ x ^ e' := (Real.rpow_pos_of_pos hx0 e').le
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have h2 : x ≤ K * x ^ (ε + e') := by
    calc x ≤ C * (1 + Real.log (2 + x)) * x ^ e := h
      _ ≤ |C| * (1 + Real.log (2 + x)) * x ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hlog0) hxe0
      _ ≤ |C| * ((1 + 3 / ε) * x ^ ε) * x ^ e' :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog1 (abs_nonneg C)) hxe
            hxe0 (by positivity)
      _ = K * x ^ (ε + e') := by rw [hK, Real.rpow_add hx0]; ring
  have hp0 : 0 < x ^ (ε + e') := Real.rpow_pos_of_pos hx0 _
  have hx1 : x ^ (ε + e') * x ^ ε = x := by
    rw [← Real.rpow_add hx0]
    have : ε + e' + ε = 1 := by rw [hε]; ring
    rw [this, Real.rpow_one]
  have h3 : x ^ ε ≤ K := by
    refine le_of_mul_le_mul_left ?_ hp0
    calc x ^ (ε + e') * x ^ ε = x := hx1
      _ ≤ K * x ^ (ε + e') := h2
      _ = x ^ (ε + e') * K := mul_comm _ _
  calc x = (x ^ ε) ^ ε⁻¹ := (Real.rpow_rpow_inv hx0.le hε0.ne').symm
    _ ≤ K ^ ε⁻¹ := Real.rpow_le_rpow (by linarith) h3 (inv_nonneg.2 hε0.le)

end KineticRiesz.Impl.LaneI.X7gIC9c
