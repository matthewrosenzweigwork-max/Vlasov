import Mathlib

/-! Elementary one-dimensional integrals behind `pres_kernel_integrals`. -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set intervalIntegral

theorem continuous_maxInvPow (a : ℝ) (ha : 0 < a) (e : ℕ) :
    Continuous (fun r : ℝ => ((max r a) ^ e)⁻¹) := by
  refine Continuous.inv₀ (by fun_prop) (fun r => ?_)
  have : 0 < max r a := lt_max_of_lt_right ha
  positivity

theorem integral_maxInvPow_split {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (e : ℕ) :
    ∫ r in (0 : ℝ)..1, ((max r a) ^ e)⁻¹ =
      a * (a ^ e)⁻¹ + ∫ r in a..1, (r ^ e)⁻¹ := by
  have hc := continuous_maxInvPow a ha e
  rw [← integral_add_adjacent_intervals (b := a) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  congr 1
  · rw [integral_congr (g := fun _ => (a ^ e)⁻¹)]
    · simp
    · intro r hr
      rw [uIcc_of_le ha.le] at hr
      simp [max_eq_right hr.2]
  · refine integral_congr (fun r hr => ?_)
    rw [uIcc_of_le ha1] at hr
    simp [max_eq_left hr.1]

theorem integral_maxInv_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ r in (0 : ℝ)..1, ((max r a) ^ 1)⁻¹ = 1 - Real.log a := by
  rw [integral_maxInvPow_split ha ha1]
  have : ∫ r in a..1, (r ^ 1)⁻¹ = Real.log (1 / a) := by
    simp only [pow_one]
    exact integral_inv_of_pos ha one_pos
  rw [this]
  simp [Real.log_inv, ha.ne']
  ring

theorem integral_maxInv_two {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ r in (0 : ℝ)..1, ((max r a) ^ 2)⁻¹ = 2 / a - 1 := by
  rw [integral_maxInvPow_split ha ha1]
  have : ∫ r in a..1, (r ^ 2)⁻¹ = a⁻¹ - 1 := by
    have h := integral_zpow (a := a) (b := 1) (n := -2) (Or.inr ⟨by norm_num, by
      rw [uIcc_of_le ha1]; exact fun h => by linarith [h.1]⟩)
    simp only [zpow_neg, zpow_ofNat] at h
    rw [h]
    norm_num
    ring
  rw [this]
  field_simp
  ring

end TerminalFieldCoulomb.Potential
