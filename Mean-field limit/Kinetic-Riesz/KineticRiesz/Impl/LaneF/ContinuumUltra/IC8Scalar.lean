module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICRate
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open scoped ENNReal NNReal

/-- Fix the small low cutoff coefficient before choosing a threshold or a datum. -/
theorem small_cutoff (C T : ℝ) (hC : 0 ≤ C) (hT : 0 ≤ T) :
    ∃ c L₀ : ℝ, 0 < c ∧ 1 ≤ L₀ ∧ ∀ lam, L₀ ≤ lam →
      1 ≤ c * lam ^ (1 / 3 : ℝ) ∧
      T * (C * (c * lam ^ (1 / 3 : ℝ)) ^ (3 : ℝ) + 1) ≤ lam / 2 := by
  let A := 4 * (T + 1) * (C + 1)
  have hA : 0 < A := by unfold A; positivity
  set c := A⁻¹ ^ (1 / 3 : ℝ) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (inv_pos.2 hA) _
  set L₀ := max 1 (max (4 * T) (c⁻¹ ^ (3 : ℝ))) with hL₀
  have hL₀1 : 1 ≤ L₀ := le_max_left _ _
  refine ⟨c, L₀, hc0, hL₀1, fun lam hlam => ?_⟩
  have hlam0 : 0 < lam := (zero_lt_one.trans_le hL₀1).trans_le hlam
  have h4 : 4 * T ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hlam)
  have h3 : c⁻¹ ^ (3 : ℝ) ≤ lam := (le_max_right _ _).trans ((le_max_right _ _).trans hlam)
  have h3' := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.2 hc0.le) _) h3
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_mul (inv_nonneg.2 hc0.le), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
    Real.rpow_one] at h3'
  refine ⟨?_, ?_⟩
  · exact (show (1 : ℝ) = c * c⁻¹ by field_simp).trans_le (mul_le_mul_of_nonneg_left h3' hc0.le)
  · have hc3 : c ^ (3 : ℝ) = A⁻¹ := by
      rw [hc, ← Real.rpow_mul (inv_nonneg.2 hA.le),
        show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
    have hL3 : (c * lam ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = A⁻¹ * lam := by
      rw [Real.mul_rpow hc0.le (Real.rpow_nonneg hlam0.le _), hc3, ← Real.rpow_mul hlam0.le,
        show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
    have hTC : T * C * A⁻¹ ≤ 1 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hA]
      unfold A
      nlinarith
    rw [hL3]
    nlinarith [mul_le_mul_of_nonneg_right hTC hlam0.le]

/-- The ENNReal absorption can be taken entirely in the finite regime; no arithmetic with
`top` is used. This is the bound after replacing both spacetime norms by IC.5. -/
theorem real_absorb_tail {J V b A H K lam L θ ξ β : ℝ}
    (hJ : 0 ≤ J) (hV : 0 ≤ V) (hb : 0 ≤ b) (hA : 0 ≤ A) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hlam : 0 < lam) (hL : 0 < L) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hβ : 0 ≤ β)
    (hsmall : b * (A * L ^ (3 : ℝ) + 1) ≤ lam / 2)
    (h : ENNReal.ofReal J ≤
      ENNReal.ofReal b * (ENNReal.ofReal A * ENNReal.ofReal (L ^ (3 : ℝ)) + 1) *
        (ENNReal.ofReal J / ENNReal.ofReal lam) +
      ENNReal.ofReal H * (ENNReal.ofReal J / ENNReal.ofReal lam) ^ (1 - θ) *
        (ENNReal.ofReal K * ENNReal.ofReal (lam ^ ξ) * ENNReal.ofReal J ^ β) ^ θ *
        (ENNReal.ofReal K * ENNReal.ofReal (L ^ ξ) * ENNReal.ofReal V ^ β)) :
    J ≤ (2 * H * K ^ θ * K) * (J / lam) ^ (1 - θ) * (lam ^ ξ * J ^ β) ^ θ *
      L ^ ξ * V ^ β := by
  have hb1 : 0 ≤ b * (A * L ^ (3 : ℝ) + 1) := by positivity
  have hη : 0 ≤ 1 - θ := sub_nonneg.2 hθ'
  have hQ : 0 ≤ J / lam := div_nonneg hJ hlam.le
  have h1 : 0 ≤ K * lam ^ ξ * J ^ β := by positivity
  have h2 : 0 ≤ K * L ^ ξ * V ^ β := by positivity
  have e1 : ENNReal.ofReal b * (ENNReal.ofReal A * ENNReal.ofReal (L ^ (3 : ℝ)) + 1) *
      (ENNReal.ofReal J / ENNReal.ofReal lam)
      = ENNReal.ofReal ((b * (A * L ^ (3 : ℝ) + 1)) * (J / lam)) := by
    rw [← ENNReal.ofReal_div_of_pos hlam, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by positivity) zero_le_one, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_mul hb1]
  have e2 : ENNReal.ofReal H * (ENNReal.ofReal J / ENNReal.ofReal lam) ^ (1 - θ) *
        (ENNReal.ofReal K * ENNReal.ofReal (lam ^ ξ) * ENNReal.ofReal J ^ β) ^ θ *
        (ENNReal.ofReal K * ENNReal.ofReal (L ^ ξ) * ENNReal.ofReal V ^ β) =
      ENNReal.ofReal (H * (J / lam) ^ (1 - θ) * (K * lam ^ ξ * J ^ β) ^ θ * (K * L ^ ξ * V ^ β)) := by
    rw [← ENNReal.ofReal_div_of_pos hlam, ENNReal.ofReal_rpow_of_nonneg hQ hη,
      ENNReal.ofReal_rpow_of_nonneg hJ hβ, ENNReal.ofReal_rpow_of_nonneg hV hβ,
      ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul hK,
      ← ENNReal.ofReal_mul (show 0 ≤ K * lam ^ ξ by positivity),
      ← ENNReal.ofReal_mul (show 0 ≤ K * L ^ ξ by positivity),
      ENNReal.ofReal_rpow_of_nonneg h1 hθ, ← ENNReal.ofReal_mul hH,
      ← ENNReal.ofReal_mul (show 0 ≤ H * (J / lam) ^ (1 - θ) by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [e1, e2, ← ENNReal.ofReal_add (mul_nonneg hb1 hQ) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hh : b * (A * L ^ (3 : ℝ) + 1) * (J / lam) ≤ J / 2 := by
    calc _ ≤ (lam / 2) * (J / lam) := mul_le_mul_of_nonneg_right hsmall hQ
      _ = _ := by field_simp
  have hy : J ≤ 2 * (H * (J / lam) ^ (1 - θ) * (K * lam ^ ξ * J ^ β) ^ θ * (K * L ^ ξ * V ^ β)) := by
    linarith
  refine hy.trans_eq ?_
  rw [mul_assoc K (lam ^ ξ), Real.mul_rpow hK (by positivity)]
  ring

end KineticRiesz.Impl.LaneF.ContinuumUltra
