module

public import KineticRiesz.Impl.LaneZ.LemEst.TimeAvgNorm

/-! Arithmetic of the LE-18 second-moment estimates, manuscript lines 4176–4200. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Est
open KineticRiesz.Impl.LaneF

def kerFactor (p K : ℝ) : ℝ :=
  Real.sqrt (K * (∫⁻ y, ENNReal.ofReal (kerMin p y)).toReal)

theorem kerFactor_nonneg (p K : ℝ) : 0 ≤ kerFactor p K := Real.sqrt_nonneg _

theorem scale_time {b p K B : ℝ} (hb : 0 < b) (hp : 1 < p) (hK : 0 ≤ K) (hB : 0 ≤ B) (e : ℝ) :
    (ENNReal.ofReal (K * (B * b ^ (-(p / 2 + e))) ^ 2 * b ^ p) * ENNReal.ofReal b *
      (∫⁻ s, ENNReal.ofReal (kerMin p s)) * ENNReal.ofReal (Real.sqrt b)) ^ ((1 : ℝ) / 2) =
    ENNReal.ofReal (B * kerFactor p K * b ^ ((1 : ℝ) / 2 + (1 / 4 - e))) := by
  let J := (∫⁻ s, ENNReal.ofReal (kerMin p s)).toReal
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  have hJe : (∫⁻ s, ENNReal.ofReal (kerMin p s)) = ENNReal.ofReal J :=
    (ENNReal.ofReal_toReal (lintegral_kerMin_lt_top hp).ne).symm
  have hpow : (b ^ (-(p / 2 + e))) ^ 2 * b ^ p * b * Real.sqrt b =
      (b ^ ((1 : ℝ) / 2 + (1 / 4 - e))) ^ 2 := by
    rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_mul_natCast hb.le,
      ← Real.rpow_add hb, ← Real.rpow_add_one hb.ne', Real.sqrt_eq_rpow, ← Real.rpow_add hb]
    norm_num
    congr 1
    ring
  have hid : K * (B * b ^ (-(p / 2 + e))) ^ 2 * b ^ p * b * J * Real.sqrt b =
      (B * kerFactor p K * b ^ ((1 : ℝ) / 2 + (1 / 4 - e))) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, show kerFactor p K ^ 2 = K * J from
      Real.sq_sqrt (mul_nonneg hK hJ), ← hpow]
    ring
  rw [hJe, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow, hid, Real.sqrt_sq (mul_nonneg (mul_nonneg hB (kerFactor_nonneg p K))
      (by positivity))]

theorem unscale_time {b : ℝ} (hb : 0 < b) (A e : ℝ) :
    ENNReal.ofReal (Real.sqrt b)⁻¹ * ENNReal.ofReal (A * b ^ ((1 : ℝ) / 2 + (1 / 4 - e))) =
    ENNReal.ofReal (A * b ^ ((1 : ℝ) / 4 - e)) := by
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add hb, ← Real.sqrt_eq_rpow,
    mul_left_comm, ← mul_assoc (Real.sqrt b)⁻¹, inv_mul_cancel₀ (Real.sqrt_pos.2 hb).ne', one_mul]

theorem sqrt_scale {b u : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hu : u ≤ Real.sqrt b) :
    Real.sqrt b * (1 + u / b) ≤ 2 := by
  calc
    _ ≤ Real.sqrt b * (1 + Real.sqrt b / b) := by gcongr
    _ = Real.sqrt b + 1 := by
      rw [mul_add, mul_one, ← mul_div_assoc, Real.mul_self_sqrt hb.le, div_self hb.ne']
    _ ≤ 2 := by linarith [(Real.sqrt_le_sqrt hb1).trans_eq Real.sqrt_one]

def logCoeff (C H : ℝ) : ℝ := 2 * C * (2 * (2 * H) ^ 2 + (2 * H) ^ 3)
theorem logCoeff_nonneg {C H : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) : 0 ≤ logCoeff C H := by
  unfold logCoeff
  positivity

theorem logCoeff_le {C H L : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (hL : 0 ≤ L) :
    2 * C * ((2 * (H * L)) ^ 2 + ((2 * (H * L)) ^ 2 + (2 * (H * L)) ^ 3)) ≤
      logCoeff C H * (1 + L) ^ 3 := by
  have h2 : L ^ 2 ≤ (1 + L) ^ 3 :=
    (show L ^ 2 ≤ (1 + L) ^ 2 by gcongr; linarith).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h3 : L ^ 3 ≤ (1 + L) ^ 3 := by gcongr; linarith
  unfold logCoeff
  calc _ = 2 * C * (2 * (2 * H) ^ 2 * L ^ 2 + (2 * H) ^ 3 * L ^ 3) := by ring
       _ ≤ 2 * C * (2 * (2 * H) ^ 2 * (1 + L) ^ 3 + (2 * H) ^ 3 * (1 + L) ^ 3) := by gcongr
       _ = _ := by ring

theorem logAbsorb {C D L : ℝ} (h3 : 3 ≤ C) (hD : D ≤ C) (hL : 0 ≤ L) :
    D * (1 + L) ^ 3 ≤ C * (1 + L) ^ C := by
  refine mul_le_mul hD ?_ (by positivity) (by linarith)
  have h3' : ((3 : ℕ) : ℝ) ≤ C := by norm_num; exact h3
  simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ 1 + L by linarith) h3'

end KineticRiesz.Pro.Est

