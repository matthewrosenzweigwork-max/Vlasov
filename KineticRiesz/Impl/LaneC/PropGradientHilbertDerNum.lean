module

public import KineticRiesz.Impl.LaneC.PropGradientHilbertPt

/-!
# prop:gradient G2 (d), part 4: per-scale numerics for `H ∇_v F` (source l.2441-2453)

* `pos_scale_bd`: `(A H L^{-α-1})² · Co H (3L)^{d+1} ≤ (A √(Co 3^{d+1}) · H · H^{1/2} L^{x_*−1})²`
  ("differentiating the position argument costs a factor `CH/L`");
* `band_scale_bd`: `(A L^{-α} δ_L^{-1})² · C H² (3L)^d (3δ_L)^d ≤ (A √(C 9^d) · H · L^{-e})²` for `δ_L ≤ 1`, `d ≥ 2`
  ("Minkowski and the velocity volume `C δ_L^d`").
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory KineticRiesz KineticRiesz.Exponents
open scoped ENNReal NNReal

variable {d : ℕ}

theorem rpow_half_sq {H : ℝ} (hH : 0 ≤ H) : (H ^ (1 / 2 : ℝ)) ^ 2 = H := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hH]
  norm_num

theorem pos_scale_real {e A Co L H : ℝ} (hCo : 0 ≤ Co) (hL : 0 < L) (hH : 0 < H) :
    (A * H * L ^ (-(alpha d e) - 1)) ^ 2 * (Co * (H * (3 * L) ^ (d + 1))) =
      (A * Real.sqrt (Co * 3 ^ (d + 1)) * (H * (H ^ (1 / 2 : ℝ) * L ^ (xStar e - 1)))) ^ 2 := by
  have hb := scale_branch_two (d := d) (e := e) hL one_pos
  rw [inv_one, mul_one, Real.one_rpow, one_mul] at hb
  have h1 : L ^ (-(alpha d e) - 1) = L ^ (-(alpha d e)) * L⁻¹ := by
    rw [Real.rpow_sub_one hL.ne', div_eq_mul_inv]
  have h2 : L ^ (xStar e - 1) = L ^ xStar e * L⁻¹ := by
    rw [Real.rpow_sub_one hL.ne', div_eq_mul_inv]
  have hs : Real.sqrt (Co * 3 ^ (d + 1)) ^ 2 = Co * 3 ^ (d + 1) := Real.sq_sqrt (by positivity)
  rw [h1, h2]
  calc (A * H * (L ^ (-(alpha d e)) * L⁻¹)) ^ 2 * (Co * (H * (3 * L) ^ (d + 1)))
      = A ^ 2 * Co * 3 ^ (d + 1) * H ^ 3 * (L⁻¹) ^ 2 * ((L ^ (-(alpha d e))) ^ 2 * L ^ (d + 1)) := by ring
    _ = A ^ 2 * Co * 3 ^ (d + 1) * H ^ 3 * (L⁻¹) ^ 2 * (L ^ xStar e) ^ 2 := by rw [hb]
    _ = _ := by
        rw [mul_pow, mul_pow, hs, mul_pow, mul_pow, rpow_half_sq hH.le, mul_pow]
        ring

theorem pos_scale_bd {e A Co L H : ℝ} (hA : 0 ≤ A) (hCo : 0 ≤ Co) (hL : 0 < L) (hH : 0 < H)
    {X : ℝ≥0∞}
    (hX : X ≤ ENNReal.ofReal (Co * min (H ^ 2 * (3 * L) ^ d) (H * (3 * L) ^ (d + 1)))) :
    ENNReal.ofReal (A * H * L ^ (-(alpha d e) - 1)) ^ 2 * X ≤
      (((A * Real.sqrt (Co * 3 ^ (d + 1)) * (H * (H ^ (1 / 2 : ℝ) * L ^ (xStar e - 1)))).toNNReal :
        ℝ≥0) : ℝ≥0∞) ^ 2 := by
  have hb : 0 ≤ A * H * L ^ (-(alpha d e) - 1) :=
    mul_nonneg (mul_nonneg hA hH.le) (Real.rpow_nonneg hL.le _)
  have hc : 0 ≤ A * Real.sqrt (Co * 3 ^ (d + 1)) * (H * (H ^ (1 / 2 : ℝ) * L ^ (xStar e - 1))) := by
    have := Real.rpow_nonneg hH.le (1 / 2 : ℝ)
    have := Real.rpow_nonneg hL.le (xStar e - 1)
    positivity
  have hX' : X ≤ ENNReal.ofReal (Co * (H * (3 * L) ^ (d + 1))) :=
    hX.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) hCo))
  calc _ ≤ ENNReal.ofReal (A * H * L ^ (-(alpha d e) - 1)) ^ 2 *
        ENNReal.ofReal (Co * (H * (3 * L) ^ (d + 1))) := mul_le_mul' le_rfl hX'
    _ = ENNReal.ofReal ((A * H * L ^ (-(alpha d e) - 1)) ^ 2 * (Co * (H * (3 * L) ^ (d + 1)))) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hb]
    _ = _ := by rw [pos_scale_real hCo hL hH, ENNReal.ofReal_pow hc]; rfl

theorem band_scale_real {e A C L H δL : ℝ} (hd : 2 ≤ d) (hC : 0 ≤ C) (hL : 0 < L) (hδ0 : 0 < δL)
    (hδ1 : δL ≤ 1) :
    (A * L ^ (-(alpha d e)) * δL⁻¹) ^ 2 * (C * (H ^ 2 * ((3 * L) ^ d * (3 * δL) ^ d))) ≤
      (A * Real.sqrt (C * 9 ^ d) * (H * L ^ (-e))) ^ 2 := by
  have hb := scale_branch_one (d := d) (e := e) hL
  have hs : Real.sqrt (C * 9 ^ d) ^ 2 = C * 9 ^ d := Real.sq_sqrt (by positivity)
  have hδd : δL ^ d * (δL⁻¹) ^ 2 ≤ 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hδ0.ne', one_pow, mul_one]
    exact pow_le_one₀ hδ0.le hδ1
  have h9 : (3 : ℝ) ^ d * 3 ^ d = 9 ^ d := by rw [← mul_pow]; norm_num
  have hQ : 0 ≤ A ^ 2 * C * 9 ^ d * H ^ 2 * (L ^ (-e)) ^ 2 := by positivity
  calc (A * L ^ (-(alpha d e)) * δL⁻¹) ^ 2 * (C * (H ^ 2 * ((3 * L) ^ d * (3 * δL) ^ d)))
      = A ^ 2 * C * (3 ^ d * 3 ^ d) * H ^ 2 * ((L ^ (-(alpha d e))) ^ 2 * L ^ d) *
          (δL ^ d * (δL⁻¹) ^ 2) := by ring
    _ = A ^ 2 * C * 9 ^ d * H ^ 2 * (L ^ (-e)) ^ 2 * (δL ^ d * (δL⁻¹) ^ 2) := by rw [hb, h9]
    _ ≤ A ^ 2 * C * 9 ^ d * H ^ 2 * (L ^ (-e)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hδd hQ
    _ = _ := by rw [mul_pow, mul_pow, hs, mul_pow]; ring

theorem band_scale_bd {e A C L H δL : ℝ} (hd : 2 ≤ d) (hA : 0 ≤ A) (hC : 0 ≤ C) (hL : 0 < L)
    (hH : 0 < H) (hδ0 : 0 < δL) (hδ1 : δL ≤ 1) {X : ℝ≥0∞}
    (hX : X ≤ ENNReal.ofReal (C * (H ^ 2 * ((3 * L) ^ d * (3 * δL) ^ d)))) :
    ENNReal.ofReal (A * L ^ (-(alpha d e)) * δL⁻¹) ^ 2 * X ≤
      (((A * Real.sqrt (C * 9 ^ d) * (H * L ^ (-e))).toNNReal : ℝ≥0) : ℝ≥0∞) ^ 2 := by
  have hb : 0 ≤ A * L ^ (-(alpha d e)) * δL⁻¹ :=
    mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hL.le _)) (inv_nonneg.2 hδ0.le)
  have hc : 0 ≤ A * Real.sqrt (C * 9 ^ d) * (H * L ^ (-e)) := by
    have := Real.rpow_nonneg hL.le (-e)
    positivity
  calc _ ≤ ENNReal.ofReal (A * L ^ (-(alpha d e)) * δL⁻¹) ^ 2 *
        ENNReal.ofReal (C * (H ^ 2 * ((3 * L) ^ d * (3 * δL) ^ d))) := mul_le_mul' le_rfl hX
    _ = ENNReal.ofReal ((A * L ^ (-(alpha d e)) * δL⁻¹) ^ 2 *
        (C * (H ^ 2 * ((3 * L) ^ d * (3 * δL) ^ d)))) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hb]
    _ ≤ ENNReal.ofReal ((A * Real.sqrt (C * 9 ^ d) * (H * L ^ (-e))) ^ 2) :=
        ENNReal.ofReal_le_ofReal (band_scale_real hd hC hL hδ0 hδ1)
    _ = _ := by rw [ENNReal.ofReal_pow hc]; rfl

end KineticRiesz.Impl.LaneC.PropGradientAux
