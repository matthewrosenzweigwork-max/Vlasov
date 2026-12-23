module

public import KineticRiesz.Impl.LaneI.X7gIC2Mass

set_option autoImplicit false

/-!
# X7g IC.2 step (e): `m^(d+3) <= K b^2 det A_h` (source l.8944-8950)

From `m^(d+2) <= 4 (2d)^d vol(B_1)^2 b^2 det (centCov h)` (step (d)) and `det A_h = m det (centCov h)` (step (b'))
for `m > 0`; the case `m = 0` is trivial. Also `0 <= det A_h`, so that real powers of `det A_h` carry no junk branch.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC2

open MeasureTheory Metric

theorem unitBall_volume_real_pos (d : ℕ) : 0 < volume.real (ball (0 : Pos d) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : Pos d) one_pos).ne' measure_ball_lt_top.ne

/-- `A_h` has nonnegative determinant. -/
theorem det_phaseMat_nonneg {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v)
    (hint : Integrable h volume) (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume) :
    0 ≤ (phaseMat h).det := by
  by_cases hm : ∫ v : Pos d, h v = 0
  · rw [det_phaseMat_of_mass_zero h0 hint hm]
  · have hmpos : 0 < ∫ v : Pos d, h v := lt_of_le_of_ne (integral_nonneg h0) (Ne.symm hm)
    rw [det_phaseMat_eq h0 hint hint2 hm]
    exact mul_nonneg hmpos.le (centCov_posDef h0 hint hint2 hmpos).det_pos.le

/-- Step (e), explicit constant. -/
theorem mass_pow_le_det {d : ℕ} (hd : 1 ≤ d) {b : ℝ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v)
    (hb : ∀ v, h v ≤ b) (hint : Integrable h volume)
    (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume) :
    (∫ v : Pos d, h v) ^ (d + 3) ≤
      4 * (2 * (d : ℝ)) ^ d * volume.real (ball (0 : Pos d) 1) ^ 2 * b ^ 2 * (phaseMat h).det := by
  by_cases hm : ∫ v : Pos d, h v = 0
  · rw [hm, det_phaseMat_of_mass_zero h0 hint hm]
    simp
  · have hmpos : 0 < ∫ v : Pos d, h v := lt_of_le_of_ne (integral_nonneg h0) (Ne.symm hm)
    have key := mass_pow_le hd h0 hb hint hint2 hmpos
    rw [det_phaseMat_eq h0 hint hint2 hm]
    calc (∫ v : Pos d, h v) ^ (d + 3) = (∫ v : Pos d, h v) * (∫ v : Pos d, h v) ^ (d + 2) := by ring
      _ ≤ (∫ v : Pos d, h v) *
          (4 * (2 * (d : ℝ)) ^ d * volume.real (ball (0 : Pos d) 1) ^ 2 * b ^ 2 *
            (centCov h).det) := mul_le_mul_of_nonneg_left key hmpos.le
      _ = _ := by ring

/-- Step (e): `m^(d+3) <= K_d b^2 det A_h` with `K_d` depending on `d` only. -/
theorem pow_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : ℝ) (h : Pos d → ℝ), (∀ v, 0 ≤ h v) → (∀ v, h v ≤ b) →
      Integrable h volume → Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume →
      (∫ v : Pos d, h v) ^ (d + 3) ≤ K * b ^ 2 * (phaseMat h).det := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨4 * (2 * (d : ℝ)) ^ d * volume.real (ball (0 : Pos d) 1) ^ 2, ?_, ?_⟩
  · have := unitBall_volume_real_pos d
    positivity
  · intro b h h0 hb hint hint2
    exact mass_pow_le_det hd h0 hb hint hint2

end KineticRiesz.Impl.LaneI.X7gIC2
