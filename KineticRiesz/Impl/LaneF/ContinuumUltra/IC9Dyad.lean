module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICUniform
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open KineticRiesz
open scoped ENNReal NNReal

@[expose] def inversecubeRadius (d : ℕ) (β Λ W : ℝ) : ℝ :=
  (Λ * W ^ (-((d : ℝ) + 3 + β))) ^ (1 / ((d : ℝ) - 1))

@[expose] def inversecubeGroupExp (d : ℕ) (β : ℝ) : ℝ :=
  (d : ℝ) - ((d : ℝ) + 3 + β) * (((d : ℝ) - 3) / ((d : ℝ) - 1))

theorem inversecube_radius_pos {Λ W β : ℝ} (hΛ : 0 < Λ) (hW : 0 < W) (d : ℕ) :
    0 < inversecubeRadius d β Λ W :=
  Real.rpow_pos_of_pos (mul_pos hΛ (Real.rpow_pos_of_pos hW _)) _

/-- At the selected radius the near and far terms have exactly the same order. -/
theorem inversecube_radius_balance {d : ℕ} (hd : 4 ≤ d) {Λ W β : ℝ} (hΛ : 0 < Λ) (hW : 0 < W) :
    let k := ((d : ℝ) - 3) / ((d : ℝ) - 1)
    let R := inversecubeRadius d β Λ W
    W ^ (d : ℝ) * R ^ ((d : ℝ) - 3) = Λ ^ k * W ^ inversecubeGroupExp d β ∧
      Λ * W ^ (-3 - β) * R ^ (-2 : ℝ) = Λ ^ k * W ^ inversecubeGroupExp d β := by
  intro k R
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hk1 : (1 / ((d : ℝ) - 1)) * ((d : ℝ) - 3) = k := by unfold k; ring
  have hk2 : 1 + (1 / ((d : ℝ) - 1)) * (-2) = k := by
    unfold k
    field_simp; ring
  have hExp : (-3 - β) + (-((d : ℝ) + 3 + β)) * ((1 / ((d : ℝ) - 1)) * (-2)) =
      inversecubeGroupExp d β := by
    unfold inversecubeGroupExp
    field_simp; ring
  constructor
  · unfold R inversecubeRadius
    rw [← Real.rpow_mul (by positivity), hk1, Real.mul_rpow hΛ.le (by positivity), ← Real.rpow_mul hW.le,
      ← mul_assoc, mul_comm (W ^ (d : ℝ)), mul_assoc, ← Real.rpow_add hW]
    congr 2
    unfold inversecubeGroupExp k
    ring
  · unfold R inversecubeRadius
    rw [← Real.rpow_mul (by positivity), Real.mul_rpow hΛ.le (by positivity), ← Real.rpow_mul hW.le]
    conv_lhs =>
      rw [show Λ * W ^ (-3 - β) *
          (Λ ^ ((1 / ((d : ℝ) - 1)) * (-2)) *
            W ^ (-((d : ℝ) + 3 + β) * ((1 / ((d : ℝ) - 1)) * (-2)))) =
          (Λ ^ (1 : ℝ) * Λ ^ ((1 / ((d : ℝ) - 1)) * (-2))) *
          (W ^ (-3 - β) * W ^ (-((d : ℝ) + 3 + β) * ((1 / ((d : ℝ) - 1)) * (-2)))) by
        rw [Real.rpow_one]
        ac_rfl]
    rw [← Real.rpow_add hΛ, ← Real.rpow_add hW, hk2, hExp]

@[expose] def inversecubeGroupCount (Λ : ℝ) : ℕ := ⌊Real.log Λ / Real.log 2⌋₊ + 1

theorem powerTwo_group_range {m Λ : ℝ} (hm : 1 ≤ m) (hΛ : m ≤ Λ) :
    ∃ k < inversecubeGroupCount Λ, (2 : ℝ) ^ k ≤ m ∧ m < 2 * (2 : ℝ) ^ k := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hΛ0 : 0 < Λ := hm0.trans_le hΛ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x := Real.log m / Real.log 2
  have hx : 0 ≤ x := div_nonneg (Real.log_nonneg hm) hl2.le
  set k := ⌊x⌋₊
  have hlo := Nat.floor_le hx
  have hhi := Nat.lt_floor_add_one x
  have hkc : (k : ℝ) * Real.log 2 ≤ Real.log m := by
    exact (le_div_iff₀ hl2).mp hlo
  have hkc' : Real.log m < ((k : ℝ) + 1) * Real.log 2 := by
    exact (div_lt_iff₀ hl2).mp hhi
  refine ⟨k, ?_, ?_, ?_⟩
  · unfold inversecubeGroupCount
    apply Nat.lt_succ_of_le
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right (Real.log_le_log hm0 hΛ) hl2.le)
  · have he := Real.exp_le_exp.mpr hkc
    rw [Real.exp_log hm0, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast] at he
    exact he
  · have he := Real.exp_lt_exp.mpr hkc'
    rw [Real.exp_log hm0, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast, mul_comm] at he
    exact he

theorem inversecube_group_count_bound {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    (inversecubeGroupCount Λ : ℝ) ≤
      (1 + (Real.log 2)⁻¹) * (1 + Real.log (2 + Λ)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hl0 : 0 ≤ Real.log (2 + Λ) := Real.log_nonneg (by linarith)
  have hm := Nat.floor_le (div_nonneg (Real.log_nonneg hΛ) hlog.le)
  have hLL := Real.log_le_log hΛ0 (show Λ ≤ 2 + Λ by linarith)
  unfold inversecubeGroupCount
  push_cast
  calc _ ≤ 1 + Real.log Λ / Real.log 2 := by linarith
    _ ≤ 1 + Real.log (2 + Λ) * (Real.log 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hLL (inv_nonneg.2 hlog.le))
    _ ≤ _ := by
      have hn : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.2 hlog.le
      nlinarith only [hl0, hn]

theorem inversecube_group_bound {d : ℕ} {Λ W : ℝ} (hΛ : 1 ≤ Λ) (hW : 1 ≤ W) (hWΛ : W ≤ Λ) :
    Λ ^ (((d : ℝ) - 3) / ((d : ℝ) - 1)) * W ^ inversecubeGroupExp d (323 / 81) ≤
      Λ ^ ClosingExp d := by
  set k := ((d : ℝ) - 3) / ((d : ℝ) - 1)
  set e := inversecubeGroupExp d (323 / 81)
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hsum : k + e = (d : ℝ) - ((d : ℝ) + 2 + 323 / 81) * k := by
    unfold e inversecubeGroupExp k
    ring
  by_cases he : 0 ≤ e
  · calc _ ≤ Λ ^ k * Λ ^ e := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (zero_le_one.trans hW) hWΛ he) (Real.rpow_nonneg hΛ0.le _)
      _ = Λ ^ (k + e) := (Real.rpow_add hΛ0 k e).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hΛ (hsum ▸ le_max_right _ _)
  · calc _ ≤ Λ ^ k * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos hW (le_of_not_ge he)) (Real.rpow_nonneg hΛ0.le _)
      _ ≤ _ := by rw [mul_one]; exact Real.rpow_le_rpow_of_exponent_le hΛ (le_max_left _ _)

end KineticRiesz.Impl.LaneF.ContinuumUltra
