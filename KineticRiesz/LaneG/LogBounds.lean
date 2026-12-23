module

public import KineticRiesz.LaneG.PairAngleLog

/-!
# Growth of the scaled logarithmic orbit (eq:logbounds, `s = 0`)

For the planar problem `Y'' = Y/|Y|²`, `Y(0) = 1`, `Y'(0) = i b` (`IsLogPair 1 1 b`), with
`R = |Y|`: `R(u) ≍ (1+|u|)√(log(2+|u|))` uniformly for `b` in a compact subinterval of
`(0, ∞)`, and `R(u)/(|u|√(2 log|u|)) → 1` uniformly.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.LaneG.PairAngle

open Complex Filter Topology Set

namespace IsLogPair

variable {z z' : ℝ → ℂ} {b : ℝ} (h : IsLogPair 1 1 b z z')
include h

theorem one_le_norm {t : ℝ} (ht : 0 ≤ t) : 1 ≤ ‖z t‖ := h.norm_ge ht

theorem mul_le_norm {t : ℝ} (ht : 0 ≤ t) : b * t ≤ ‖z t‖ := by
  have h1 := h.normSq_ge ht
  have hb := h.hv
  have hn := norm_nonneg (z t)
  nlinarith [sq_nonneg (b * t - ‖z t‖), sq_nonneg (b * t + ‖z t‖)]

theorem speed_sq (t : ℝ) : ‖z' t‖ ^ 2 = b ^ 2 + 2 * Real.log ‖z t‖ := by
  have e := h.energy t
  rw [Real.log_pow, one_pow, Real.log_one, mul_zero, sub_zero, one_mul] at e
  push_cast at e
  linarith

theorem norm_le_impl {t : ℝ} (ht : 0 ≤ t) :
    ‖z t‖ ≤ 1 + t * Real.sqrt (b ^ 2 + 2 * Real.log ‖z t‖) := by
  have hbound : ∀ x ∈ Icc (0 : ℝ) t, ‖z' x‖ ≤ Real.sqrt (b ^ 2 + 2 * Real.log ‖z t‖) := by
    intro x hx
    rw [← Real.sqrt_sq (norm_nonneg (z' x)), h.speed_sq x]
    refine Real.sqrt_le_sqrt ?_
    have h1 : ‖z x‖ ≤ ‖z t‖ := h.strictMonoOn_norm.monotoneOn hx.1 ht hx.2
    have h2 := Real.log_le_log (lt_of_lt_of_le one_pos (h.one_le_norm hx.1)) h1
    linarith
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (f := z) (f' := z')
    (fun x _ => (h.dz x).hasDerivWithinAt) (fun x hx => hbound x (Ico_subset_Icc_self hx)) t
    (right_mem_Icc.2 ht)
  rw [sub_zero] at hseg
  have h0 : ‖z 0‖ = 1 := h.norm_zero_eq
  have := norm_sub_norm_le (z t) (z 0)
  linarith

theorem deriv_norm_ge {t : ℝ} (ht : 0 < t) :
    Real.sqrt (2 * Real.log ‖z t‖) ≤ (star (z t) * z' t).re / ‖z t‖ := by
  have hn : 0 < ‖z t‖ := norm_pos_iff.2 (h.ne t)
  have hpos : 0 < (star (z t) * z' t).re / ‖z t‖ := div_pos (h.re_pos ht) hn
  rw [← Real.sqrt_sq hpos.le, h.radial_sq t]
  refine Real.sqrt_le_sqrt ?_
  have h1 := h.one_le_norm ht.le
  have hu : 1 / ‖z t‖ ≤ 1 := by rw [div_le_one hn]; exact h1
  have hu0 : 0 < 1 / ‖z t‖ := by positivity
  have hsq : (1 / ‖z t‖) ^ 2 ≤ 1 := by nlinarith
  rw [Real.log_div one_ne_zero hn.ne', Real.log_one]
  have := h.c0_pos
  nlinarith

theorem norm_sub_ge {T t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t) :
    (t - T) * Real.sqrt (2 * Real.log ‖z T‖) ≤ ‖z t‖ - ‖z T‖ := by
  set m := Real.sqrt (2 * Real.log ‖z T‖)
  have hmono : MonotoneOn (fun s => ‖z s‖ - s * m) (Icc T t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T t)
      (f' := fun s => (star (z s) * z' s).re / ‖z s‖ - m)
      ((h.continuous_z.norm.sub (continuous_id.mul continuous_const)).continuousOn)
      (fun s _ => ((h.hasDerivAt_norm s).sub ((hasDerivAt_id s).mul_const m) |>.congr_deriv
        (by simp)).hasDerivWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have hs0 : 0 < s := lt_of_le_of_lt hT hs.1
    have h1 := h.deriv_norm_ge hs0
    have h2 : ‖z T‖ ≤ ‖z s‖ := h.strictMonoOn_norm.monotoneOn hT hs0.le hs.1.le
    have h3 : m ≤ Real.sqrt (2 * Real.log ‖z s‖) :=
      Real.sqrt_le_sqrt (by
        have := Real.log_le_log (lt_of_lt_of_le one_pos (h.one_le_norm hT)) h2; linarith)
    show 0 ≤ _ - m
    linarith
  have := hmono (left_mem_Icc.2 hTt) (right_mem_Icc.2 hTt) hTt
  simp only at this
  nlinarith

/-- Upper comparability from the implicit bound `X ≤ 1 + t √(b² + 2 log X)`. -/
theorem norm_le_compare {t : ℝ} (ht : 0 ≤ t) {b₂ : ℝ} (hb₂ : b ≤ b₂) :
    ‖z t‖ ≤ (1 / Real.sqrt (Real.log 2) + Real.sqrt ((b₂ ^ 2 + 2 * |Real.log (2 * b₂ ^ 2 + 8)|) /
      Real.log 2 + 4)) * ((1 + t) * Real.sqrt (Real.log (2 + t))) := by
  have hb := h.hv
  have hb2 : b ^ 2 ≤ b₂ ^ 2 := pow_le_pow_left₀ hb.le hb₂ 2
  set X := ‖z t‖ with hX
  have hX1 : 1 ≤ X := h.one_le_norm ht
  have himp := h.norm_le_impl ht
  rw [← hX] at himp
  set A := 2 * b₂ ^ 2 + 8 with hA
  have hApos : 0 < A := by positivity
  -- step 1: `X ≤ A (1+t)²`
  have hstep1 : X ≤ A * (1 + t) ^ 2 := by
    have hlog : Real.log X ≤ X := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h1 : X - 1 ≤ t * Real.sqrt (b₂ ^ 2 + 2 * X) := by
      have : Real.sqrt (b ^ 2 + 2 * Real.log X) ≤ Real.sqrt (b₂ ^ 2 + 2 * X) :=
        Real.sqrt_le_sqrt (by linarith)
      nlinarith
    rcases le_or_gt X 2 with hX2 | hX2
    · nlinarith [sq_nonneg t]
    · have hs := Real.sq_sqrt (show 0 ≤ b₂ ^ 2 + 2 * X by positivity)
      have hsq0 := Real.sqrt_nonneg (b₂ ^ 2 + 2 * X)
      have h2 : (X - 1) ^ 2 ≤ t ^ 2 * (b₂ ^ 2 + 2 * X) := by
        have h3 : 0 ≤ X - 1 := by linarith
        calc (X - 1) ^ 2 ≤ (t * Real.sqrt (b₂ ^ 2 + 2 * X)) ^ 2 := pow_le_pow_left₀ h3 h1 2
          _ = t ^ 2 * (b₂ ^ 2 + 2 * X) := by rw [mul_pow, hs]
      have h4 : X ^ 2 / 4 ≤ (X - 1) ^ 2 := by nlinarith
      have h5 : X ≤ A * t ^ 2 := by
        have h6 : b₂ ^ 2 ≤ b₂ ^ 2 * X / 2 := by nlinarith [sq_nonneg b₂]
        have h7 : X ^ 2 ≤ X * (A * t ^ 2) := by
          rw [hA]; nlinarith [sq_nonneg t, mul_le_mul_of_nonneg_left h6 (sq_nonneg t)]
        by_contra hc; push Not at hc
        nlinarith
      nlinarith [sq_nonneg t]
  -- step 2
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : Real.log 2 ≤ Real.log (2 + t) := Real.log_le_log two_pos (by linarith)
  have hLpos : 0 < Real.log (2 + t) := hl2.trans_le hL
  set B := (b₂ ^ 2 + 2 * |Real.log A|) / Real.log 2 + 4 with hB
  have hlogX : Real.log X ≤ Real.log A + 2 * Real.log (2 + t) := by
    have := Real.log_le_log (by linarith) hstep1
    rw [Real.log_mul hApos.ne' (by positivity), Real.log_pow] at this
    have h1 : Real.log (1 + t) ≤ Real.log (2 + t) := Real.log_le_log (by linarith) (by linarith)
    push_cast at this; linarith
  have hQ : b ^ 2 + 2 * Real.log X ≤ B * Real.log (2 + t) := by
    have h1 : b₂ ^ 2 + 2 * |Real.log A| ≤ (b₂ ^ 2 + 2 * |Real.log A|) / Real.log 2 *
        Real.log (2 + t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hL (by positivity)
    have h2 := le_abs_self (Real.log A)
    rw [hB, add_mul]; linarith
  have hsqrt : Real.sqrt (b ^ 2 + 2 * Real.log X) ≤ Real.sqrt B * Real.sqrt (Real.log (2 + t)) := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hQ
  have hone : 1 ≤ 1 / Real.sqrt (Real.log 2) * Real.sqrt (Real.log (2 + t)) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hl2), one_mul]
    exact Real.sqrt_le_sqrt hL
  have hs1 := Real.sqrt_nonneg (Real.log (2 + t))
  have hs2 := Real.sqrt_nonneg B
  have hs3 : 0 ≤ 1 / Real.sqrt (Real.log 2) := by positivity
  calc X ≤ 1 + t * (Real.sqrt B * Real.sqrt (Real.log (2 + t))) :=
        himp.trans (by gcongr)
    _ ≤ (1 / Real.sqrt (Real.log 2) + Real.sqrt B) * ((1 + t) * Real.sqrt (Real.log (2 + t))) := by
        nlinarith [mul_nonneg ht hs3, mul_nonneg ht hs1, mul_nonneg (mul_nonneg ht hs3) hs1]

/-- Lower comparability. -/
theorem norm_ge_compare {t : ℝ} (ht : 0 ≤ t) {b₁ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ ≤ b) :
    min (1 / 4) (1 / ((1 + max 2 (8 / b₁ ^ 2)) * Real.sqrt (Real.log (2 + max 2 (8 / b₁ ^ 2))))) *
      ((1 + t) * Real.sqrt (Real.log (2 + t))) ≤ ‖z t‖ := by
  set T₀ := max 2 (8 / b₁ ^ 2) with hT₀
  have hT2 : 2 ≤ T₀ := le_max_left _ _
  have hT8 : 8 / b₁ ^ 2 ≤ T₀ := le_max_right _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases le_or_gt T₀ t with htT | htT
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
    have ht2 : 2 ≤ t := hT2.trans htT
    have hs := h.norm_sub_ge (T := t / 2) (t := t) (by linarith) (by linarith)
    have hm := h.mul_le_norm (t := t / 2) (by linarith)
    have hbt : b₁ * (t / 2) ≤ ‖z (t / 2)‖ :=
      (mul_le_mul_of_nonneg_right hb (by linarith)).trans hm
    have hsq : 2 + t ≤ (b₁ * (t / 2)) ^ 2 := by
      have h1 : 8 ≤ b₁ ^ 2 * t := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < b₁ ^ 2)).1 (hT8.trans htT)
        linarith
      nlinarith
    have hlog : Real.log (2 + t) ≤ 2 * Real.log ‖z (t / 2)‖ := by
      have h1 : 2 + t ≤ ‖z (t / 2)‖ ^ 2 :=
        hsq.trans (pow_le_pow_left₀ (by positivity) hbt 2)
      have := Real.log_le_log (by linarith) h1
      rwa [Real.log_pow] at this
    have hsqrt : Real.sqrt (Real.log (2 + t)) ≤ Real.sqrt (2 * Real.log ‖z (t / 2)‖) :=
      Real.sqrt_le_sqrt hlog
    have hn0 : 0 ≤ ‖z (t / 2)‖ := norm_nonneg _
    have hs0 := Real.sqrt_nonneg (Real.log (2 + t))
    have e : t - t / 2 = t / 2 := by ring
    rw [e] at hs
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ t / 2 by linarith)]
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    have hD : 0 < (1 + T₀) * Real.sqrt (Real.log (2 + T₀)) :=
      mul_pos (by linarith) (Real.sqrt_pos.2 (Real.log_pos (by linarith)))
    have hle : (1 + t) * Real.sqrt (Real.log (2 + t)) ≤ (1 + T₀) * Real.sqrt (Real.log (2 + T₀)) :=
      mul_le_mul (by linarith) (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith)))
        (Real.sqrt_nonneg _) (by linarith)
    rw [one_div, inv_mul_le_iff₀ hD]
    have := h.one_le_norm ht
    nlinarith

/-- Upper ratio bound. -/
theorem ratio_le {t : ℝ} (ht : 1 < t) {b₂ Φ : ℝ} (hb₂ : b ≤ b₂) (hΦ : ‖z t‖ ≤ Φ) :
    ‖z t‖ / (t * Real.sqrt (2 * Real.log t)) ≤ 1 / (t * Real.sqrt (2 * Real.log t)) +
      Real.sqrt ((b₂ ^ 2 + 2 * Real.log Φ) / (2 * Real.log t)) := by
  have hb := h.hv
  have hLt : 0 < Real.log t := Real.log_pos ht
  have hd : 0 < t * Real.sqrt (2 * Real.log t) := mul_pos (by linarith) (Real.sqrt_pos.2 (by linarith))
  have hn1 := h.one_le_norm (by linarith : (0 : ℝ) ≤ t)
  have himp := h.norm_le_impl (by linarith : (0 : ℝ) ≤ t)
  have hlog := Real.log_le_log (by linarith) hΦ
  have hb2 : b ^ 2 ≤ b₂ ^ 2 := pow_le_pow_left₀ hb.le hb₂ 2
  have h1 : Real.sqrt (b ^ 2 + 2 * Real.log ‖z t‖) ≤ Real.sqrt (b₂ ^ 2 + 2 * Real.log Φ) :=
    Real.sqrt_le_sqrt (by linarith)
  rw [Real.sqrt_div' _ (by linarith : (0 : ℝ) ≤ 2 * Real.log t), div_le_iff₀ hd, add_mul,
    one_div_mul_cancel hd.ne']
  have e : Real.sqrt (b₂ ^ 2 + 2 * Real.log Φ) / Real.sqrt (2 * Real.log t) *
      (t * Real.sqrt (2 * Real.log t)) = t * Real.sqrt (b₂ ^ 2 + 2 * Real.log Φ) := by
    field_simp
  rw [e]
  nlinarith

/-- Lower ratio bound. -/
theorem ratio_ge {t δ b₁ : ℝ} (ht : 1 < t) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb : b₁ ≤ b)
    (hb₁ : 0 < b₁) (hbt : 1 ≤ b₁ * δ * t) :
    (1 - δ) * Real.sqrt (Real.log (b₁ * δ * t) / Real.log t) ≤
      ‖z t‖ / (t * Real.sqrt (2 * Real.log t)) := by
  have hLt : 0 < Real.log t := Real.log_pos ht
  have hd : 0 < t * Real.sqrt (2 * Real.log t) := mul_pos (by linarith) (Real.sqrt_pos.2 (by linarith))
  have hs := h.norm_sub_ge (T := δ * t) (t := t) (by positivity) (by nlinarith)
  have hm := h.mul_le_norm (t := δ * t) (by positivity)
  have hbt' : b₁ * δ * t ≤ ‖z (δ * t)‖ := by
    have := mul_le_mul_of_nonneg_right hb (show 0 ≤ δ * t by positivity)
    rw [mul_assoc]; linarith
  have hlog := Real.log_le_log (by linarith) hbt'
  have hl0 : 0 ≤ Real.log (b₁ * δ * t) := Real.log_nonneg hbt
  have hsq : Real.sqrt (2 * Real.log (b₁ * δ * t)) ≤ Real.sqrt (2 * Real.log ‖z (δ * t)‖) :=
    Real.sqrt_le_sqrt (by linarith)
  have hn0 := norm_nonneg (z (δ * t))
  rw [le_div_iff₀ hd]
  have e : (1 - δ) * Real.sqrt (Real.log (b₁ * δ * t) / Real.log t) * (t * Real.sqrt (2 * Real.log t))
      = (t - δ * t) * Real.sqrt (2 * Real.log (b₁ * δ * t)) := by
    rw [Real.sqrt_div' _ hLt.le, Real.sqrt_mul' 2 hLt.le, Real.sqrt_mul' 2 hl0]
    have : 0 < Real.sqrt (Real.log t) := Real.sqrt_pos.2 hLt
    field_simp
  rw [e]
  have h1 : 0 ≤ t - δ * t := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq h1]

end IsLogPair

/-! ### Elementary limits -/

theorem tendsto_log_add_div_log {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => Real.log (a + t) / Real.log t) atTop (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ => Real.log (1 + a / t)) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := a)).div_atTop tendsto_id)).log (by norm_num)
    simpa using this
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (h0.div_atTop Real.tendsto_log_atTop)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have ht0 : 0 < t := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have e : a + t = t * (1 + a / t) := by field_simp; ring
  rw [e, Real.log_mul ht0.ne' (by positivity)]
  field_simp

theorem tendsto_log_mul_div_log {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => Real.log (a * t) / Real.log t) atTop (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := Real.log a)).div_atTop Real.tendsto_log_atTop
  have h2 := h1.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  rw [Real.log_mul ha.ne' (by linarith)]
  field_simp

theorem tendsto_loglog_div_log :
    Tendsto (fun t => Real.log (Real.log (2 + t)) / Real.log t) atTop (𝓝 0) := by
  have hL : Tendsto (fun t : ℝ => Real.log (2 + t)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 tendsto_id)
  have h1 : Tendsto (fun t => Real.log (Real.log (2 + t)) / Real.log (2 + t)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have h2 := h1.mul (tendsto_log_add_div_log (a := 2) two_pos)
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hl : Real.log (2 + t) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hl1 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  field_simp

theorem tendsto_logBound_Q {C b₂ : ℝ} (hC : 0 < C) :
    Tendsto (fun t => (b₂ ^ 2 + 2 * Real.log (C * ((1 + t) * Real.sqrt (Real.log (2 + t))))) /
      (2 * Real.log t)) atTop (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := b₂ ^ 2 + 2 * Real.log C)).div_atTop
    (Real.tendsto_log_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
  have h2 := (h1.add (tendsto_log_add_div_log (a := 1) one_pos)).add
    (tendsto_loglog_div_log.const_mul (1 / 2))
  rw [zero_add, mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hl2 : 0 < Real.log (2 + t) := Real.log_pos (by linarith)
  rw [Real.log_mul hC.ne' (by positivity), Real.log_mul (by linarith)
    (Real.sqrt_pos.2 hl2).ne', Real.log_sqrt hl2.le]
  field_simp
  ring

theorem tendsto_logBound_inv :
    Tendsto (fun t => 1 / (t * Real.sqrt (2 * Real.log t))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => Real.sqrt (2 * Real.log t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
  have := tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_atTop₀ h1)
  refine this.congr fun t => ?_
  simp [one_div, Function.comp]

/-- Reduction to nonnegative times via the reflection `t ↦ conj Y(-t)`. -/
theorem IsLogPair.exists_abs {b : ℝ} {Y Y' : ℝ → ℂ} (h : IsLogPair 1 1 b Y Y') (u : ℝ) :
    ∃ Z Z' : ℝ → ℂ, IsLogPair 1 1 b Z Z' ∧ ‖Y u‖ = ‖Z |u|‖ := by
  rcases le_or_gt 0 u with hu | hu
  · exact ⟨Y, Y', h, by rw [abs_of_nonneg hu]⟩
  · refine ⟨_, _, h.reflect, ?_⟩
    rw [abs_of_neg hu]
    simp

end KineticRiesz.LaneG.PairAngle

namespace KineticRiesz.LaneG

open Complex Filter Topology Set

/-- eq:logbounds (l.5926-5931 consumer form): for the scaled `s = 0` orbit `Y`, uniformly in
`b ∈ [b₁, b₂] ⊂ (0, ∞)`, `R(u) = |Y(u)| ≍ (1+|u|)√(log(2+|u|))` and
`R(u)/(|u|√(2 log|u|)) → 1` as `|u| → ∞`. -/
theorem logOrbit_bounds {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) :
    (∃ c C : ℝ, 0 < c ∧ ∀ b ∈ Set.Icc b₁ b₂, ∀ Y Y' : ℝ → ℂ, PairAngle.IsLogPair 1 1 b Y Y' →
        ∀ u, c * ((1 + |u|) * Real.sqrt (Real.log (2 + |u|))) ≤ ‖Y u‖ ∧
          ‖Y u‖ ≤ C * ((1 + |u|) * Real.sqrt (Real.log (2 + |u|)))) ∧
    (∀ ε > 0, ∃ U : ℝ, ∀ b ∈ Set.Icc b₁ b₂, ∀ Y Y' : ℝ → ℂ, PairAngle.IsLogPair 1 1 b Y Y' →
        ∀ u, U ≤ |u| → |‖Y u‖ / (|u| * Real.sqrt (2 * Real.log |u|)) - 1| ≤ ε) := by
  set Cup := 1 / Real.sqrt (Real.log 2) + Real.sqrt ((b₂ ^ 2 + 2 * |Real.log (2 * b₂ ^ 2 + 8)|) /
      Real.log 2 + 4) with hCup
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCpos : 0 < Cup := add_pos_of_pos_of_nonneg (by positivity) (Real.sqrt_nonneg _)
  set T₀ := max 2 (8 / b₁ ^ 2) with hT₀
  have hT2 : 2 ≤ T₀ := le_max_left _ _
  refine ⟨⟨min (1 / 4) (1 / ((1 + T₀) * Real.sqrt (Real.log (2 + T₀)))), Cup,
    lt_min (by norm_num) (one_div_pos.2 (mul_pos (by linarith)
      (Real.sqrt_pos.2 (Real.log_pos (by linarith))))), ?_⟩, ?_⟩
  · intro b hb Y Y' h u
    obtain ⟨Z, Z', hZ, hnorm⟩ := h.exists_abs u
    rw [hnorm]
    exact ⟨hZ.norm_ge_compare (abs_nonneg u) hb₁ hb.1, hZ.norm_le_compare (abs_nonneg u) hb.2⟩
  · intro ε hε
    set δ := min ε 1 / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < 1 := by have := min_le_right ε 1; linarith
    have hδε : 2 * δ ≤ ε := by have := min_le_left ε 1; linarith
    have hE2 : ∀ᶠ t : ℝ in atTop, 1 ≤ b₁ * δ * t :=
      (tendsto_id.const_mul_atTop (show 0 < b₁ * δ by positivity)).eventually_ge_atTop 1
    have hE3 : ∀ᶠ t : ℝ in atTop, (1 - δ) ^ 2 ≤ Real.log (b₁ * δ * t) / Real.log t :=
      ((PairAngle.tendsto_log_mul_div_log (show 0 < b₁ * δ by positivity)).eventually
        (lt_mem_nhds (show (1 - δ) ^ 2 < 1 by nlinarith))).mono fun _ h => h.le
    have hE4 : ∀ᶠ t : ℝ in atTop, 1 / (t * Real.sqrt (2 * Real.log t)) ≤ ε / 2 :=
      (PairAngle.tendsto_logBound_inv.eventually
        (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))).mono fun _ h => h.le
    have hE5 : ∀ᶠ t : ℝ in atTop,
        (b₂ ^ 2 + 2 * Real.log (Cup * ((1 + t) * Real.sqrt (Real.log (2 + t))))) /
          (2 * Real.log t) ≤ (1 + ε / 2) ^ 2 :=
      ((PairAngle.tendsto_logBound_Q (b₂ := b₂) hCpos).eventually
        (gt_mem_nhds (show (1 : ℝ) < (1 + ε / 2) ^ 2 by nlinarith))).mono fun _ h => h.le
    obtain ⟨U, hU⟩ := eventually_atTop.1
      ((((eventually_gt_atTop 1).and hE2).and hE3).and (hE4.and hE5))
    refine ⟨U, fun b hb Y Y' h u hu => ?_⟩
    obtain ⟨Z, Z', hZ, hnorm⟩ := h.exists_abs u
    rw [hnorm]
    obtain ⟨⟨⟨ht1, ht2⟩, ht3⟩, ht4, ht5⟩ := hU _ hu
    set t := |u|
    have hup := hZ.ratio_le ht1 hb.2 (hZ.norm_le_compare (by linarith) hb.2)
    have hlo := hZ.ratio_ge ht1 hδ0 hδ1 hb.1 hb₁ ht2
    have hsq1 : 1 - δ ≤ Real.sqrt (Real.log (b₁ * δ * t) / Real.log t) :=
      Real.le_sqrt_of_sq_le ht3
    have hsq2 : Real.sqrt ((b₂ ^ 2 + 2 * Real.log (Cup * ((1 + t) *
        Real.sqrt (Real.log (2 + t))))) / (2 * Real.log t)) ≤ 1 + ε / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, ht5⟩
    rw [abs_sub_le_iff]
    constructor
    · linarith
    · have : (1 - δ) * (1 - δ) ≤ (1 - δ) * Real.sqrt (Real.log (b₁ * δ * t) / Real.log t) :=
        mul_le_mul_of_nonneg_left hsq1 (by linarith)
      nlinarith

end KineticRiesz.LaneG
