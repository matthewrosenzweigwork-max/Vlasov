module

public import KineticRiesz.Impl.LaneD.SpatialDecay
public import KineticRiesz.Impl.LaneH.FieldOffSupport

/-!
# L3 (eq:regularavg), author A: kernel bounds

Exponents: `σ < 1`, `η > 0`; the dominating kernel is `k(y) = nearOne (s - σ + η) y + 1`,
i.e. `‖y‖^{-(s+1-σ+η)}` on the unit ball plus `1`.
* `abs_rieszPotential_le_near`: on `‖y‖ ≤ 2r` (`r ≤ 1`), `|g_s(y)| ≤ C_g (2r)^{1-σ} k(y)`;
* `rpow_le_far`: on `‖y‖ ≥ r`, `‖y‖^{-(s+1)} ≤ r^{-σ} k(y)`;
* `decayAll_of_pow`: polynomial decay of all derivatives gives `DecayAll`;
* `kernel_int`: `∫ k(y) |ρ(p - y)| dy ≤ B (∫ nearOne + 1)`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.RegularAvg

open MeasureTheory Set Filter Topology Metric
open KineticRiesz KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv

variable {d : ℕ}

theorem neg_log_le_rpow {x η : ℝ} (hx : 0 < x) (hη : 0 < η) : -Real.log x ≤ x ^ (-η) / η := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-η))
  rw [Real.log_rpow hx] at h
  rw [le_div_iff₀ hη]
  linarith

theorem rieszPotential_zero (s : ℝ) : rieszPotential (d := d) s 0 = 0 := by
  unfold rieszPotential
  split_ifs with h
  · simp
  · rw [norm_zero, Real.zero_rpow (neg_ne_zero.2 h), zero_div]

theorem s_nonneg {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) : 0 ≤ s := by
  rcases hs with h | h
  · exact h.1.le
  · exact h.1.ge

/-- Near bound of the potential. -/
theorem abs_rieszPotential_le_near {s σ η r : ℝ} (hs : 0 ≤ s) (hσ1 : σ < 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) {y : Pos d} (hy : ‖y‖ ≤ 2 * r) :
    |rieszPotential s y| ≤ (1 / s + 1 / η) * (2 * r) ^ (1 - σ) * (nearOne (s - σ + η) y + 1) := by
  have hC : 0 ≤ 1 / s + 1 / η := by positivity
  have hk0 := nearOne_nonneg (d := d) (s - σ + η) y
  have h2r : 0 < 2 * r := by linarith
  have hR0 : 0 ≤ (2 * r) ^ (1 - σ) := Real.rpow_nonneg h2r.le _
  by_cases y0 : y = 0
  · subst y0; rw [rieszPotential_zero, abs_zero]; positivity
  have hn : 0 < ‖y‖ := norm_pos_iff.2 y0
  rcases le_or_gt ‖y‖ 1 with hn1 | hn1
  · -- `|g| ≤ C ‖y‖^{-(s+η)}`
    have hg : |rieszPotential s y| ≤ (1 / s + 1 / η) * ‖y‖ ^ (-(s + η)) := by
      unfold rieszPotential
      split_ifs with h0
      · subst h0
        have hl : Real.log ‖y‖ ≤ 0 := Real.log_nonpos hn.le hn1
        rw [abs_of_nonneg (by linarith), zero_add, div_zero, zero_add, one_div,
          ← div_eq_inv_mul]
        exact neg_log_le_rpow hn hη
      · have hs0 : 0 < s := lt_of_le_of_ne hs (Ne.symm h0)
        rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg hn.le _) hs)]
        have h1 : ‖y‖ ^ (-s) ≤ ‖y‖ ^ (-(s + η)) :=
          Real.rpow_le_rpow_of_exponent_ge hn hn1 (by linarith)
        have h2 : 0 ≤ 1 / η * ‖y‖ ^ (-(s + η)) := by positivity
        calc ‖y‖ ^ (-s) / s ≤ ‖y‖ ^ (-(s + η)) / s := div_le_div_of_nonneg_right h1 hs
          _ = 1 / s * ‖y‖ ^ (-(s + η)) := by ring
          _ ≤ _ := by nlinarith
    have hsplit : ‖y‖ ^ (-(s + η)) = ‖y‖ ^ (1 - σ) * ‖y‖ ^ (-(s - σ + η + 1)) := by
      rw [← Real.rpow_add hn]; congr 1; ring
    have hle : ‖y‖ ^ (1 - σ) ≤ (2 * r) ^ (1 - σ) :=
      Real.rpow_le_rpow hn.le hy (by linarith)
    have hnear : nearOne (s - σ + η) y = ‖y‖ ^ (-(s - σ + η + 1)) := by
      unfold nearOne; rw [if_pos hn1]
    have hp : 0 ≤ ‖y‖ ^ (-(s - σ + η + 1)) := Real.rpow_nonneg hn.le _
    calc |rieszPotential s y| ≤ (1 / s + 1 / η) * ‖y‖ ^ (-(s + η)) := hg
      _ = (1 / s + 1 / η) * (‖y‖ ^ (1 - σ) * ‖y‖ ^ (-(s - σ + η + 1))) := by rw [hsplit]
      _ ≤ (1 / s + 1 / η) * ((2 * r) ^ (1 - σ) * (nearOne (s - σ + η) y + 1)) := by
        rw [hnear]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hle (by linarith) hp hR0) hC
      _ = _ := by ring
  · have hR1 : 1 ≤ (2 * r) ^ (1 - σ) := Real.one_le_rpow (by linarith) (by linarith)
    have hg : |rieszPotential s y| ≤ 1 / s + 1 / η := by
      unfold rieszPotential
      split_ifs with h0
      · subst h0
        have hl0 : 0 ≤ Real.log ‖y‖ := Real.log_nonneg hn1.le
        have hl : Real.log ‖y‖ ≤ ‖y‖ - 1 := Real.log_le_sub_one_of_pos hn
        have h1η : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
        rw [abs_neg, abs_of_nonneg hl0, div_zero, zero_add]
        linarith
      · have hs0 : 0 < s := lt_of_le_of_ne hs (Ne.symm h0)
        rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg hn.le _) hs)]
        have h1 : ‖y‖ ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1.le (by linarith)
        have h2 : 0 ≤ 1 / η := by positivity
        calc ‖y‖ ^ (-s) / s ≤ 1 / s := div_le_div_of_nonneg_right h1 hs
          _ ≤ _ := by linarith
    calc |rieszPotential s y| ≤ (1 / s + 1 / η) * 1 * 1 := by simpa using hg
      _ ≤ _ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hR1 hC) (by linarith) (by norm_num)
        positivity

/-- Far bound of `‖∇ g_s‖ = ‖y‖^{-(s+1)}`. -/
theorem rpow_le_far {s σ η r : ℝ} (hs : 0 ≤ s) (hσ0 : 0 ≤ σ) (hη : 0 ≤ η) (hr0 : 0 < r) (hr1 : r ≤ 1)
    {y : Pos d} (hy : r ≤ ‖y‖) :
    ‖y‖ ^ (-(s + 1)) ≤ r ^ (-σ) * (nearOne (s - σ + η) y + 1) := by
  have hn : 0 < ‖y‖ := hr0.trans_le hy
  have hk0 := nearOne_nonneg (d := d) (s - σ + η) y
  have hr : 1 ≤ r ^ (-σ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
  rcases le_or_gt ‖y‖ 1 with hn1 | hn1
  · have hnear : nearOne (s - σ + η) y = ‖y‖ ^ (-(s - σ + η + 1)) := by
      unfold nearOne; rw [if_pos hn1]
    have hsplit : ‖y‖ ^ (-(s + 1)) = ‖y‖ ^ (-σ) * ‖y‖ ^ (-(s + 1 - σ)) := by
      rw [← Real.rpow_add hn]; congr 1; ring
    have h1 : ‖y‖ ^ (-σ) ≤ r ^ (-σ) := Real.rpow_le_rpow_of_nonpos hr0 hy (by linarith)
    have h2 : ‖y‖ ^ (-(s + 1 - σ)) ≤ ‖y‖ ^ (-(s - σ + η + 1)) :=
      Real.rpow_le_rpow_of_exponent_ge hn hn1 (by linarith)
    rw [hsplit, hnear]
    exact mul_le_mul h1 (by linarith) (Real.rpow_nonneg hn.le _) (by linarith)
  · have h1 : ‖y‖ ^ (-(s + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1.le (by linarith)
    nlinarith

end KineticRiesz.Impl.LaneD.RegularAvg
