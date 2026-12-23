module

public import KineticRiesz.Impl.LaneD.X7gNear
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICRestrictedDensity

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Metric KineticRiesz
open KineticRiesz.Impl.LaneD.X7g
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Polynomial size of the existing density-envelope constant, uniformly in the slab bound. -/
theorem densPConstE_le_pow {f₀ : Phase d → ℝ} {S L : ℝ} (hL : 1 ≤ L)
    (hS : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal S) :
    KineticRiesz.Impl.LaneE.X5d.densPConstE f₀ 1 L ≤
      (ENNReal.ofReal S * ENNReal.ofReal ((2 * Real.sqrt d) ^ d) * volume (ball (0 : Pos d) 1)) *
        ENNReal.ofReal (L ^ d) := by
  have hL' : 0 ≤ L + 1 := by linarith
  have hR : Real.sqrt (∑ _i : Fin d, (L + 1) ^ 2) = Real.sqrt d * (L + 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hL']
  have h1 : Real.sqrt d * (L + 1) ≤ (2 * Real.sqrt d) * L := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (sub_nonneg.mpr hL)]
  rw [KineticRiesz.Impl.LaneE.X5d.densPConstE, ENNReal.ofReal_one, one_mul, hR,
    Measure.addHaar_closedBall volume _ (by positivity), finrank_euclideanSpace_fin]
  have hpow := pow_le_pow_left₀ (show 0 ≤ Real.sqrt d * (L + 1) by positivity) h1 d
  calc
    _ ≤ ENNReal.ofReal S * (ENNReal.ofReal (((2 * Real.sqrt d) * L) ^ d) * volume (ball (0 : Pos d) 1)) :=
        mul_le_mul' hS (mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) le_rfl)
    _ = _ := by
      rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
      ac_rfl

/-- Near/far split at radius `1/L`. A label density `ρ ≤ D L^d` contributes at most
`(D · integrable unit-ball norm + 1) L³`, uniformly in the target. -/
theorem low_force_convolution {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2)
    {ρ : Pos d → ℝ≥0∞} (hρ : Measurable ρ) (hMass : ∫⁻ y, ρ y ≤ 1)
    {D : ℝ≥0∞} {L : ℝ} (hL : 1 ≤ L) (hD : ∀ y, ρ y ≤ D * ENNReal.ofReal (L ^ d))
    (x : Pos d) :
    ∫⁻ y, ‖rieszForce s (x - y)‖ₑ * ρ y ≤
      (D * (∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ) + 1) *
        ENNReal.ofReal (L ^ (3 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  set R := L⁻¹ with hR
  have hR0 : 0 < R := inv_pos.2 hL0
  let K : Pos d → ℝ≥0∞ := fun y => ‖rieszForce s (x - y)‖ₑ
  let U := ball x R
  have hUm : MeasurableSet U := measurableSet_ball
  have hKm : Measurable K := by
    have hM : Measurable (rieszForce (d := d) s) := by
      unfold rieszForce
      exact (measurable_norm.pow_const _).inv.smul measurable_id
    exact (hM.comp (measurable_const.sub measurable_id)).enorm
  have hn : ∫⁻ y in U, K y =
      ENNReal.ofReal (R ^ ((d : ℝ) - 1 - s)) *
        ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ := by
    rw [← lintegral_ball_rieszForce hR0, ← lintegral_indicator hUm,
      ← lintegral_indicator measurableSet_ball, ← lintegral_sub_left_eq_self _ x]
    refine lintegral_congr fun y => ?_
    have he : x - (x - y) = y := by abel
    have hu : x - y ∈ U ↔ y ∈ ball (0 : Pos d) R := by
      simp only [U, mem_ball, dist_eq_norm, sub_zero]
      rw [show x - y - x = -y by abel, norm_neg]
    by_cases hy : y ∈ ball (0 : Pos d) R
    · rw [indicator_of_mem hy, indicator_of_mem (hu.2 hy)]
      exact congrArg (fun t => ‖rieszForce s t‖ₑ) he
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hu.1 h))]
  have hFar : ∀ y ∉ U, K y ≤ ENNReal.ofReal (L ^ (s + 1)) := by
    intro y hy
    have hry : R ≤ ‖x - y‖ := by
      simpa only [U, mem_ball, dist_eq_norm, norm_sub_rev y x, not_lt] using hy
    have hy0 : x - y ≠ 0 := norm_pos_iff.1 (hR0.trans_le hry)
    change ‖rieszForce s (x-y)‖ₑ ≤ ENNReal.ofReal (L ^ (s+1))
    rw [← ofReal_norm,norm_rieszForce_eq hy0]
    apply ENNReal.ofReal_le_ofReal
    calc ‖x - y‖ ^ (-(s + 1)) ≤ R ^ (-(s + 1)) :=
      Real.rpow_le_rpow_of_nonpos hR0 hry (by linarith)
    _ = L ^ (s + 1) := by rw [hR, Real.inv_rpow hL0.le, ← Real.rpow_neg hL0.le, neg_neg]
  have hSplit : (fun y => K y * ρ y) =
      fun y => (U.indicator K y) * ρ y + (Uᶜ.indicator K y) * ρ y := by
    funext y
    by_cases hy : y ∈ U
    · simp only [indicator_of_mem hy, indicator_of_notMem (show y ∉ Uᶜ from fun h => h hy),
        zero_mul, add_zero]
    · simp only [indicator_of_notMem hy, indicator_of_mem (show y ∈ Uᶜ from hy),
        zero_mul, zero_add]
  have hBoundNear :
      ∫⁻ y, U.indicator K y * ρ y ≤
        (D * ENNReal.ofReal (L ^ (s + 1))) *
          ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ := by
    calc
      _ ≤ ∫⁻ y, U.indicator K y * (D * ENNReal.ofReal (L ^ d)) :=
          lintegral_mono fun y => mul_le_mul' le_rfl (hD y)
      _ = _ := by
        rw [lintegral_mul_const _ (hKm.indicator hUm), lintegral_indicator hUm, hn]
        have hpow : ENNReal.ofReal (L ^ d) * ENNReal.ofReal (R ^ ((d : ℝ) - 1 - s)) =
          ENNReal.ofReal (L ^ (s + 1)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hL0.le _), hR,
            Real.inv_rpow hL0.le, ← Real.rpow_neg hL0.le, ← Real.rpow_natCast,
            ← Real.rpow_add hL0]
          congr 2
          ring
        rw [← hpow]
        ac_rfl
  have hBoundFar : ∫⁻ y, (Uᶜ.indicator K y) * ρ y ≤ ENNReal.ofReal (L ^ (s + 1)) := by
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (L ^ (s + 1)) * ρ y := by
          refine lintegral_mono fun y => mul_le_mul' ?_ le_rfl
          by_cases hy : y ∈ U
          · rw [indicator_of_notMem (show y ∉ Uᶜ from fun h => h hy)]
            exact zero_le
          · rw [indicator_of_mem (show y ∈ Uᶜ from hy)]
            exact hFar y hy
      _ ≤ _ := by
        rw [lintegral_const_mul _ hρ]
        exact mul_le_of_le_one_right' hMass
  have hp : ENNReal.ofReal (L ^ (s + 1)) ≤ ENNReal.ofReal (L ^ (3 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
  have hmNear : Measurable (fun y : Pos d => U.indicator K y * ρ y) := (hKm.indicator hUm).mul hρ
  rw [hSplit, lintegral_add_left hmNear, add_mul, one_mul]
  refine add_le_add (hBoundNear.trans ?_) (hBoundFar.trans hp)
  rw [mul_right_comm]
  exact mul_le_mul' le_rfl hp

end KineticRiesz.Impl.LaneF.ContinuumUltra
