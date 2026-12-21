module

public import KineticRiesz.Impl.LaneG.I1C2Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# I1-C2, node C2-7 (part 1): the limiting direction, uniformly in `b` (lane F)

Source l.5947-5948: "For `R ≥ 2` the remaining angle in absolute value is bounded by
`C∫_R^∞ v^{-2} dv = C/R`." With the polar angle `α' = b/R²` (`R²α' = b`, PairAngleLog) and
eq:logbounds `R(u) ≥ c(1+u)√(log 2)` uniformly for `b ∈ [b₁, b₂]` (G's staged `logOrbit_bounds`),
the remaining angle is `≤ C/(1+u)` for `u ≥ 0`, uniformly over all unit log pairs; hence
`|Y(u)/|Y(u)| - e^{iθ(b)}| ≤ C/(1+u)` (`θ(b) = thetaLog b`, G's staged `angleInf_eq`, `dir_eq`).

This is the uniform-in-`b` direction rate flagged as the main risk of C2-7 in the plan.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology MeasureTheory KineticRiesz KineticRiesz.LaneG

/-- `∫_u^T K/(1+s)² ds ≤ K/(1+u)` for `0 ≤ u ≤ T`. -/
theorem integral_inv_one_add_sq_le {K u T : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) (huT : u ≤ T) :
    ∫ s in u..T, K / (1 + s) ^ 2 ≤ K / (1 + u) := by
  have hd : ∀ x ∈ uIcc u T, HasDerivAt (fun s => -K / (1 + s)) (K / (1 + x) ^ 2) x := by
    intro x hx
    rw [uIcc_of_le huT] at hx
    have hx0 : (1 + x) ≠ 0 := by linarith [hx.1]
    have := ((hasDerivAt_id x).const_add 1).inv hx0
    have h2 := this.const_mul (-K)
    convert h2 using 1
    · funext s; simp [div_eq_mul_inv]
    · simp only [id]; field_simp
  have hint : IntervalIntegrable (fun s => K / (1 + s) ^ 2) volume u T := by
    refine (ContinuousOn.intervalIntegrable ?_)
    refine continuousOn_const.div (by fun_prop) fun x hx => ?_
    rw [uIcc_of_le huT] at hx
    exact pow_ne_zero 2 (by linarith [hx.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have h1 : 0 ≤ K / (1 + T) := div_nonneg hK (by linarith)
  have e : -K / (1 + T) - -K / (1 + u) = K / (1 + u) - K / (1 + T) := by ring
  rw [e]
  linarith

/-- The remaining polar angle of a unit log pair is `≤ C/(1+u)`, uniformly in `b ∈ [b₁,b₂]`. -/
theorem angle_tail_le {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc b₁ b₂, ∀ Y Y' : ℝ → ℂ, PairAngle.IsLogPair 1 1 b Y Y' →
      ∀ u : ℝ, 0 ≤ u →
        |PairAngle.IsLogPair.angleInf 1 b Y - PairAngle.IsLogPair.angle 1 b Y u| ≤ C / (1 + u) := by
  obtain ⟨⟨c, C, hc, hcC⟩, -⟩ := logOrbit_bounds (b₂ := b₂) hb₁
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max b₂ 0 / (c ^ 2 * Real.log 2), by positivity, fun b hb Y Y' h u hu => ?_⟩
  set K := max b₂ 0 / (c ^ 2 * Real.log 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set g : ℝ → ℝ := fun s => 1 * b / ‖Y s‖ ^ 2 with hg
  have hb0 : 0 < b := hb₁.trans_le hb.1
  have hgc : Continuous g := h.continuous_angvel
  have hg0 : ∀ s, 0 ≤ g s := fun s => by positivity
  have hgK : ∀ s, 0 ≤ s → g s ≤ K / (1 + s) ^ 2 := by
    intro s hs
    have hlo := (hcC b hb Y Y' h s).1
    have hL : Real.log 2 ≤ Real.log (2 + |s|) :=
      Real.log_le_log two_pos (by linarith [abs_nonneg s])
    have hsq : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (2 + |s|)) := Real.sqrt_le_sqrt hL
    rw [abs_of_nonneg hs] at hlo hsq
    have h1 : c * ((1 + s) * Real.sqrt (Real.log 2)) ≤ ‖Y s‖ := by
      refine le_trans ?_ hlo
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by linarith)) hc.le
    have h0 : 0 ≤ c * ((1 + s) * Real.sqrt (Real.log 2)) := by positivity
    have h2 : (c * ((1 + s) * Real.sqrt (Real.log 2))) ^ 2 ≤ ‖Y s‖ ^ 2 := pow_le_pow_left₀ h0 h1 2
    have e : (c * ((1 + s) * Real.sqrt (Real.log 2))) ^ 2 = c ^ 2 * Real.log 2 * (1 + s) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hl2.le]; ring
    rw [e] at h2
    have hpos : 0 < c ^ 2 * Real.log 2 * (1 + s) ^ 2 := by positivity
    show 1 * b / ‖Y s‖ ^ 2 ≤ max b₂ 0 / (c ^ 2 * Real.log 2) / (1 + s) ^ 2
    rw [div_div, one_mul]
    exact div_le_div₀ (by positivity) (le_trans hb.2 (le_max_left _ _)) hpos h2
  -- partial integrals
  have hpart : ∀ T, u ≤ T →
      0 ≤ PairAngle.IsLogPair.angle 1 b Y T - PairAngle.IsLogPair.angle 1 b Y u ∧
        PairAngle.IsLogPair.angle 1 b Y T - PairAngle.IsLogPair.angle 1 b Y u ≤ K / (1 + u) := by
    intro T huT
    have e : PairAngle.IsLogPair.angle 1 b Y T - PairAngle.IsLogPair.angle 1 b Y u = ∫ s in u..T, g s := by
      simp only [PairAngle.IsLogPair.angle]
      exact intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)
    rw [e]
    constructor
    · exact intervalIntegral.integral_nonneg huT fun s _ => hg0 s
    · refine le_trans ?_ (integral_inv_one_add_sq_le hK0 hu huT)
      refine intervalIntegral.integral_mono_on huT (hgc.intervalIntegrable _ _) ?_ ?_
      · refine (ContinuousOn.intervalIntegrable ?_)
        refine continuousOn_const.div (by fun_prop) fun x hx => ?_
        rw [uIcc_of_le huT] at hx
        exact pow_ne_zero 2 (by linarith [hx.1])
      · intro s hs
        exact hgK s (hu.trans hs.1)
  have hlim : Tendsto (fun T => PairAngle.IsLogPair.angle 1 b Y T - PairAngle.IsLogPair.angle 1 b Y u) atTop
      (𝓝 (PairAngle.IsLogPair.angleInf 1 b Y - PairAngle.IsLogPair.angle 1 b Y u)) :=
    h.tendsto_angle.sub_const _
  have hev := eventually_ge_atTop u
  have hlo : 0 ≤ PairAngle.IsLogPair.angleInf 1 b Y - PairAngle.IsLogPair.angle 1 b Y u :=
    ge_of_tendsto hlim (hev.mono fun T hT => (hpart T hT).1)
  have hup : PairAngle.IsLogPair.angleInf 1 b Y - PairAngle.IsLogPair.angle 1 b Y u ≤ K / (1 + u) :=
    le_of_tendsto hlim (hev.mono fun T hT => (hpart T hT).2)
  rw [abs_of_nonneg hlo]
  exact hup

theorem norm_exp_sub_exp_le (a c : ℝ) :
    ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * c)‖ ≤ |a - c| := by
  have e : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * c) =
      Complex.exp (Complex.I * c) * (Complex.exp (Complex.I * ((a - c : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    push_cast
    ring_nf
  rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - c)).trans_eq (Real.norm_eq_abs _)

/-- Forward direction rate: `|Y/|Y| - e^{iθ(b)}| ≤ C/(1+u)` for `u ≥ 0`, uniformly in `b`. -/
theorem dir_pos_le {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc b₁ b₂, ∀ Y Y' : ℝ → ℂ, PairAngle.IsLogPair 1 1 b Y Y' →
      ∀ u : ℝ, 0 ≤ u →
        ‖Y u * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (Complex.I * (pairTheta 0 b : ℂ))‖ ≤ C / (1 + u) := by
  obtain ⟨C, hC, hT⟩ := angle_tail_le (b₂ := b₂) hb₁
  refine ⟨C, hC, fun b hb Y Y' h u hu => ?_⟩
  have hθ : pairTheta 0 b = PairAngle.IsLogPair.angleInf 1 b Y := by
    rw [h.angleInf_eq, Real.sqrt_one, div_one]
    simp [pairTheta]
  rw [h.dir_eq u, hθ]
  refine (norm_exp_sub_exp_le _ _).trans ?_
  rw [abs_sub_comm]
  exact hT b hb Y Y' h u hu

/-- Backward direction rate: `|Y/|Y| - e^{-iθ(b)}| ≤ C/(1-u)` for `u ≤ 0` (reflection). -/
theorem dir_neg_le {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc b₁ b₂, ∀ Y Y' : ℝ → ℂ, PairAngle.IsLogPair 1 1 b Y Y' →
      ∀ u : ℝ, u ≤ 0 →
        ‖Y u * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ)))‖ ≤
          C / (1 - u) := by
  obtain ⟨C, hC, hD⟩ := dir_pos_le (b₂ := b₂) hb₁
  refine ⟨C, hC, fun b hb Y Y' h u hu => ?_⟩
  have h1 := hD b hb _ _ h.reflect (-u) (by linarith)
  simp only [neg_neg, norm_star] at h1
  have e : Y u * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (-(Complex.I * (pairTheta 0 b : ℂ))) =
      star (star (Y u) * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (Complex.I * (pairTheta 0 b : ℂ))) := by
    rw [star_sub, star_mul', star_star]
    congr 1
    · congr 1
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    · rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
  rw [e, norm_star]
  simpa [sub_eq_add_neg] using h1

/-- A complex number with nonnegative real part is within `2|Im|` of its modulus. -/
theorem norm_sub_norm_le_of_re_nonneg {ζ : ℂ} (hre : 0 ≤ ζ.re) :
    ‖ζ - (‖ζ‖ : ℂ)‖ ≤ 2 * |ζ.im| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := Complex.norm_le_abs_re_add_abs_im ζ
  have h2 := Complex.re_le_norm ζ
  rw [abs_of_nonneg hre] at h1
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [abs_of_nonpos (by linarith : ζ.re - ‖ζ‖ ≤ 0)]
  linarith

/-- Velocity versus position direction: `|Y' - |Y'| Y/|Y|| ≤ 2b/|Y|` for `u ≥ 0`. -/
theorem vel_sub_dir_pos {b : ℝ} {Y Y' : ℝ → ℂ} (h : PairAngle.IsLogPair 1 1 b Y Y') {u : ℝ}
    (hu : 0 ≤ u) :
    ‖Y' u - (‖Y' u‖ : ℂ) * (Y u * ((‖Y u‖ : ℂ))⁻¹)‖ ≤ 2 * b / ‖Y u‖ := by
  have hR : 0 < ‖Y u‖ := norm_pos_iff.2 (h.ne u)
  have hRc : ((‖Y u‖ : ℂ)) ≠ 0 := by exact_mod_cast hR.ne'
  set w := star (Y u) * Y' u with hw
  set ζ := w * ((‖Y u‖ : ℂ))⁻¹ with hζ
  have hY' : Y' u = Y u * ((‖Y u‖ : ℂ))⁻¹ * ζ := by
    rw [h.deriv_eq u, hζ, ← hw]; field_simp
  have hnζ : ‖ζ‖ = ‖Y' u‖ := by
    rw [hζ, hw, norm_mul, norm_mul, norm_star, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
    field_simp
  have hre : 0 ≤ ζ.re := by
    have : 0 ≤ w.re := by
      rcases hu.lt_or_eq with hu | hu
      · exact (h.re_pos hu).le
      · rw [hw, ← hu]; exact h.re_zero.ge
    rw [hζ, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp only [mul_zero, sub_zero]
    exact mul_nonneg this (inv_nonneg.2 hR.le)
  have him : ζ.im = b / ‖Y u‖ := by
    rw [hζ, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hw,
      h.angmom u]
    field_simp
    ring
  have he : ‖Y u * ((‖Y u‖ : ℂ))⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_inv_cancel₀ hR.ne'
  have e : Y' u - (‖Y' u‖ : ℂ) * (Y u * ((‖Y u‖ : ℂ))⁻¹) =
      Y u * ((‖Y u‖ : ℂ))⁻¹ * (ζ - (‖ζ‖ : ℂ)) := by
    rw [hnζ]; nth_rw 1 [hY']; ring
  rw [e, norm_mul, he, one_mul]
  refine (norm_sub_norm_le_of_re_nonneg hre).trans ?_
  rw [him, abs_of_pos (by have := h.hv; positivity)]
  ring_nf
  rfl

end KineticRiesz.Impl.LaneG.I1C2
