module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# th:failure (iv), node Fiv5e: integrating the leading tidal term (source l.6631-6639)

"To integrate the leading term in eq:tide, use eq:tails and the uniform bound `|y(hu)| ≤ Ch` to obtain
`h^{-2} ∫_0^h y(t) dt → w ∫_0^1 u du = w/2` and `h^{-3} ∫_0^h (h-t) y(t) dt → w ∫_0^1 (1-u) u du = w/6`."

Quantitative form (the source's dominated convergence made explicit): if `‖y(t)‖ ≤ C h` on `[0,h]` (I1-C2 (d)) and
`‖t⁻¹ y(t) - w‖ ≤ ε` on `[ch, h]` (I1-C2 (e), eq:tails), `0 < c ≤ 1`, then both normalised integrals are within
`C c + c ‖w‖ + ε` of `w/2` and `w/6`. Letting `ε → 0` (eventually in `N`, for fixed `c`) and then `c → 0` gives the limits.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.Fiv5

open MeasureTheory Set intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The common split: on `[0,ch]` use the uniform bound, on `[ch,h]` use the tail bound. -/
theorem norm_integral_split_le {g : ℝ → E} {h c A B : ℝ} (hh : 0 < h) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hg : IntervalIntegrable g volume 0 h)
    (hA : ∀ t ∈ Icc 0 (c * h), ‖g t‖ ≤ A) (hB : ∀ t ∈ Icc (c * h) h, ‖g t‖ ≤ B) :
    ‖∫ t in (0 : ℝ)..h, g t‖ ≤ A * (c * h) + B * h := by
  have hch : 0 ≤ c * h := by positivity
  have hch' : c * h ≤ h := by nlinarith
  rw [← integral_add_adjacent_intervals (hg.mono_set (by
      rw [uIcc_of_le hch, uIcc_of_le hh.le]; exact Icc_subset_Icc le_rfl hch'))
    (hg.mono_set (by
      rw [uIcc_of_le hch', uIcc_of_le hh.le]; exact Icc_subset_Icc hch le_rfl))]
  have h1 : ‖∫ t in (0 : ℝ)..(c * h), g t‖ ≤ A * (c * h - 0) :=
    norm_integral_le_of_norm_le_const (fun x hx => hA x (by
      rw [uIoc_of_le hch] at hx; exact Ioc_subset_Icc_self hx)) |>.trans_eq
      (by rw [abs_of_nonneg (by linarith)])
  have h2 : ‖∫ t in (c * h)..h, g t‖ ≤ B * (h - c * h) :=
    norm_integral_le_of_norm_le_const (fun x hx => hB x (by
      rw [uIoc_of_le hch'] at hx; exact Ioc_subset_Icc_self hx)) |>.trans_eq
      (by rw [abs_of_nonneg (by linarith)])
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB h ⟨hch', le_rfl⟩)
  calc ‖(∫ t in (0 : ℝ)..(c * h), g t) + ∫ t in (c * h)..h, g t‖
      ≤ ‖∫ t in (0 : ℝ)..(c * h), g t‖ + ‖∫ t in (c * h)..h, g t‖ := norm_add_le _ _
    _ ≤ A * (c * h - 0) + B * (h - c * h) := add_le_add h1 h2
    _ ≤ A * (c * h) + B * h := by nlinarith

/-- **Fiv5e (first average, l.6635):** `‖h⁻² ∫_0^h y - w/2‖ ≤ C c + c‖w‖ + ε`. -/
theorem norm_avg_sub_half_le {y : ℝ → E} {w : E} {h c C ε : ℝ} (hh : 0 < h) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hy : IntervalIntegrable y volume 0 h) (hC : ∀ t ∈ Icc 0 h, ‖y t‖ ≤ C * h)
    (htail : ∀ t ∈ Icc (c * h) h, ‖t⁻¹ • y t - w‖ ≤ ε) :
    ‖(h ^ 2)⁻¹ • (∫ t in (0 : ℝ)..h, y t) - (1 / 2 : ℝ) • w‖ ≤ C * c + c * ‖w‖ + ε := by
  have hch' : c * h ≤ h := by nlinarith
  have hw : ∫ t in (0 : ℝ)..h, t • w = (h ^ 2 / 2) • w := by
    rw [intervalIntegral.integral_smul_const, integral_id]; congr 1; ring
  have hlin : IntervalIntegrable (fun t : ℝ => t • w) volume 0 h :=
    (continuous_id.smul continuous_const).intervalIntegrable _ _
  have hsplit := norm_integral_split_le (g := fun t => y t - t • w) (A := C * h + c * h * ‖w‖)
    (B := ε * h) hh hc0 hc1 (hy.sub hlin)
    (fun t ht => by
      have h1 := hC t ⟨ht.1, ht.2.trans hch'⟩
      calc ‖y t - t • w‖ ≤ ‖y t‖ + ‖t • w‖ := norm_sub_le _ _
        _ ≤ C * h + c * h * ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          gcongr
          exact ht.2)
    (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      have h1 := htail t ht
      have : y t - t • w = t • (t⁻¹ • y t - w) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg ht0.le]
      calc t * ‖t⁻¹ • y t - w‖ ≤ h * ε := mul_le_mul ht.2 h1 (norm_nonneg _) hh.le
        _ = ε * h := mul_comm _ _)
  rw [intervalIntegral.integral_sub hy hlin, hw] at hsplit
  have hh2 : 0 < h ^ 2 := by positivity
  have hrw : (h ^ 2)⁻¹ • (∫ t in (0 : ℝ)..h, y t) - (1 / 2 : ℝ) • w =
      (h ^ 2)⁻¹ • ((∫ t in (0 : ℝ)..h, y t) - (h ^ 2 / 2) • w) := by
    rw [smul_sub, smul_smul]; congr 2; field_simp
  rw [hrw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh2.le)]
  calc (h ^ 2)⁻¹ * ‖(∫ t in (0 : ℝ)..h, y t) - (h ^ 2 / 2) • w‖
      ≤ (h ^ 2)⁻¹ * ((C * h + c * h * ‖w‖) * (c * h) + ε * h * h) :=
        mul_le_mul_of_nonneg_left hsplit (inv_nonneg.2 hh2.le)
    _ = C * c + c * c * ‖w‖ + ε := by field_simp
    _ ≤ C * c + c * ‖w‖ + ε := by
        have : c * c * ‖w‖ ≤ c * ‖w‖ := by
          have := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hc0.le (norm_nonneg w))
          nlinarith
        linarith

/-- **Fiv5e (second average, l.6637):** `‖h⁻³ ∫_0^h (h-t) y - w/6‖ ≤ C c + c‖w‖ + ε`. -/
theorem norm_avg2_sub_sixth_le {y : ℝ → E} {w : E} {h c C ε : ℝ} (hh : 0 < h) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hy : IntervalIntegrable y volume 0 h) (hC : ∀ t ∈ Icc 0 h, ‖y t‖ ≤ C * h)
    (htail : ∀ t ∈ Icc (c * h) h, ‖t⁻¹ • y t - w‖ ≤ ε) :
    ‖(h ^ 3)⁻¹ • (∫ t in (0 : ℝ)..h, (h - t) • y t) - (1 / 6 : ℝ) • w‖ ≤ C * c + c * ‖w‖ + ε := by
  have hch' : c * h ≤ h := by nlinarith
  have hw : ∫ t in (0 : ℝ)..h, ((h - t) * t) • w = (h ^ 3 / 6) • w := by
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have : (fun t : ℝ => (h - t) * t) = fun t => h * t - t ^ 2 := by ext t; ring
    rw [this, intervalIntegral.integral_sub (f := fun t : ℝ => h * t) (g := fun t : ℝ => t ^ 2)
      (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    ring
  have hyh : IntervalIntegrable (fun t => (h - t) • y t) volume 0 h :=
    hy.continuousOn_smul (continuous_const.sub continuous_id).continuousOn
  have hlin : IntervalIntegrable (fun t : ℝ => ((h - t) * t) • w) volume 0 h :=
    (((continuous_const.sub continuous_id).mul continuous_id).smul continuous_const).intervalIntegrable _ _
  have hsplit := norm_integral_split_le (g := fun t => (h - t) • y t - ((h - t) * t) • w)
    (A := h * (C * h + c * h * ‖w‖)) (B := h * (ε * h)) hh hc0 hc1 (hyh.sub hlin)
    (fun t ht => by
      have h1 := hC t ⟨ht.1, ht.2.trans hch'⟩
      have hht : 0 ≤ h - t := by linarith [ht.2]
      have : (h - t) • y t - ((h - t) * t) • w = (h - t) • (y t - t • w) := by
        rw [smul_sub, smul_smul]
      rw [this, norm_smul, Real.norm_of_nonneg hht]
      refine mul_le_mul (by linarith [ht.1]) ?_ (norm_nonneg _) hh.le
      calc ‖y t - t • w‖ ≤ ‖y t‖ + ‖t • w‖ := norm_sub_le _ _
        _ ≤ C * h + c * h * ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          gcongr
          exact ht.2)
    (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      have hht : 0 ≤ h - t := by linarith [ht.2]
      have h1 := htail t ht
      have : (h - t) • y t - ((h - t) * t) • w = ((h - t) * t) • (t⁻¹ • y t - w) := by
        rw [smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one]
      rw [this, norm_smul, Real.norm_of_nonneg (mul_nonneg hht ht0.le)]
      have hht' : h - t ≤ h := by linarith
      calc (h - t) * t * ‖t⁻¹ • y t - w‖ ≤ h * h * ε :=
            mul_le_mul (mul_le_mul hht' ht.2 ht0.le hh.le) h1 (norm_nonneg _) (by positivity)
        _ = h * (ε * h) := by ring)
  rw [intervalIntegral.integral_sub hyh hlin, hw] at hsplit
  have hh3 : 0 < h ^ 3 := by positivity
  have hrw : (h ^ 3)⁻¹ • (∫ t in (0 : ℝ)..h, (h - t) • y t) - (1 / 6 : ℝ) • w =
      (h ^ 3)⁻¹ • ((∫ t in (0 : ℝ)..h, (h - t) • y t) - (h ^ 3 / 6) • w) := by
    rw [smul_sub, smul_smul]; congr 2; field_simp
  rw [hrw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh3.le)]
  calc (h ^ 3)⁻¹ * ‖(∫ t in (0 : ℝ)..h, (h - t) • y t) - (h ^ 3 / 6) • w‖
      ≤ (h ^ 3)⁻¹ * (h * (C * h + c * h * ‖w‖) * (c * h) + h * (ε * h) * h) :=
        mul_le_mul_of_nonneg_left hsplit (inv_nonneg.2 hh3.le)
    _ = C * c + c * c * ‖w‖ + ε := by field_simp
    _ ≤ C * c + c * ‖w‖ + ε := by
        have : c * c * ‖w‖ ≤ c * ‖w‖ := by
          have := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hc0.le (norm_nonneg w))
          nlinarith
        linarith

end KineticRiesz.Impl.LaneD.Fiv5
