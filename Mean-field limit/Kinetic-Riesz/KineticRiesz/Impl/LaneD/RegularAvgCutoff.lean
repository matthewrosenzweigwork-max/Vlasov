module

public import KineticRiesz.Impl.LaneD.RegularAvgKernel
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# L3 (eq:regularavg), author A: the smooth cutoff at radius `r` and the split `g = g₁ + g₂`

`cut r y = χ(y / r)` with `χ = 1` on the unit ball and `0` off the ball of radius `2`;
`g₁ = cut r · g_s` (near part), `g₂ = (1 - cut r) · g_s` (far part).
* `abs_near_le`: `|g₁ y| ≤ C_g (2r)^{1-σ} k(y)`;
* `hasFDerivAt_far`, `norm_fderiv_far_le`: `g₂` is differentiable everywhere and
  `‖D g₂ y‖ ≤ (1 + 2 C_g C_χ) r^{-σ} k(y)`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneD.RegularAvg

open MeasureTheory Set Filter Topology Metric
open KineticRiesz KineticRiesz.LaneA KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneH

variable {d : ℕ}

/-- The fixed bump: `1` on the closed unit ball, support the open ball of radius `2`. -/
@[expose] noncomputable def bump0 : ContDiffBump (0 : Pos d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff at radius `r`. -/
@[expose] noncomputable def cut (r : ℝ) (y : Pos d) : ℝ := (bump0 : ContDiffBump (0 : Pos d)) (r⁻¹ • y)

theorem cut_nonneg (r : ℝ) (y : Pos d) : 0 ≤ cut r y := ContDiffBump.nonneg' _ _

theorem cut_le_one (r : ℝ) (y : Pos d) : cut r y ≤ 1 := ContDiffBump.le_one _

theorem norm_inv_smul {r : ℝ} (hr : 0 < r) (y : Pos d) : ‖r⁻¹ • y‖ = r⁻¹ * ‖y‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]

theorem cut_eq_one {r : ℝ} (hr : 0 < r) {y : Pos d} (hy : ‖y‖ ≤ r) : cut r y = 1 := by
  unfold cut
  refine ContDiffBump.one_of_mem_closedBall _ ?_
  rw [mem_closedBall, dist_zero_right, norm_inv_smul hr]
  show r⁻¹ * ‖y‖ ≤ 1
  rw [inv_mul_le_iff₀ hr]; linarith

theorem cut_eq_zero {r : ℝ} (hr : 0 < r) {y : Pos d} (hy : 2 * r ≤ ‖y‖) : cut r y = 0 := by
  unfold cut
  refine ContDiffBump.zero_of_le_dist _ ?_
  rw [dist_zero_right, norm_inv_smul hr]
  show 2 ≤ r⁻¹ * ‖y‖
  rw [le_inv_mul_iff₀ hr]; linarith

theorem exists_bound_fderiv_bump0 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (bump0 : ContDiffBump (0 : Pos d)) x‖ ≤ C := by
  have hc : Continuous (fderiv ℝ (bump0 : ContDiffBump (0 : Pos d))) :=
    ((bump0 : ContDiffBump (0 : Pos d)).contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support
    ((bump0 : ContDiffBump (0 : Pos d)).hasCompactSupport.fderiv (𝕜 := ℝ))
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

theorem hasFDerivAt_cut (r : ℝ) (y : Pos d) :
    HasFDerivAt (cut r) ((fderiv ℝ (bump0 : ContDiffBump (0 : Pos d)) (r⁻¹ • y)).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ (Pos d))) y := by
  have h1 : HasFDerivAt (bump0 : ContDiffBump (0 : Pos d))
      (fderiv ℝ (bump0 : ContDiffBump (0 : Pos d)) (r⁻¹ • y)) (r⁻¹ • y) :=
    (((bump0 : ContDiffBump (0 : Pos d)).contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  exact h1.comp y ((hasFDerivAt_id y).const_smul r⁻¹)

theorem norm_dcut_le {r : ℝ} (hr : 0 < r) {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ (bump0 : ContDiffBump (0 : Pos d)) x‖ ≤ C) (y : Pos d) :
    ‖(fderiv ℝ (bump0 : ContDiffBump (0 : Pos d)) (r⁻¹ • y)).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ (Pos d))‖ ≤ C * r⁻¹ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h2 : ‖r⁻¹ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ r⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    exact mul_le_of_le_one_right (inv_pos.2 hr).le (ContinuousLinearMap.norm_id_le)
  exact mul_le_mul (hC _) h2 (ContinuousLinearMap.opNorm_nonneg _)
    ((ContinuousLinearMap.opNorm_nonneg _).trans (hC 0))

theorem dcut_eq_zero {r : ℝ} (hr : 0 < r) {y : Pos d} (hy : 2 * r < ‖y‖) :
    fderiv ℝ (bump0 : ContDiffBump (0 : Pos d)) (r⁻¹ • y) = 0 := by
  have hn : r⁻¹ • y ∉ tsupport (bump0 : ContDiffBump (0 : Pos d)) := by
    rw [ContDiffBump.tsupport_eq, mem_closedBall, dist_zero_right, norm_inv_smul hr, not_le]
    show 2 < r⁻¹ * ‖y‖
    rw [lt_inv_mul_iff₀ hr]; linarith
  by_contra h
  exact hn (support_fderiv_subset ℝ (Function.mem_support.2 h))

/-- The near part `g₁ = cut r · g_s` is dominated by `C_g (2r)^{1-σ} k`. -/
theorem abs_near_le {s σ η r : ℝ} (hs : 0 ≤ s) (hσ1 : σ < 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (y : Pos d) :
    |cut r y * rieszPotential s y| ≤
      (1 / s + 1 / η) * (2 * r) ^ (1 - σ) * (nearOne (s - σ + η) y + 1) := by
  rcases le_or_gt (2 * r) ‖y‖ with h | h
  · rw [cut_eq_zero hr0 h, zero_mul, abs_zero]
    have := nearOne_nonneg (d := d) (s - σ + η) y
    have : 0 ≤ (2 * r) ^ (1 - σ) := Real.rpow_nonneg (by linarith) _
    positivity
  · rw [abs_mul, abs_of_nonneg (cut_nonneg r y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le_one r y)).trans
      (abs_rieszPotential_le_near hs hσ1 hη hη1 hr0 hr1 h.le)

/-- The derivative of the far part. -/
@[expose] noncomputable def dfar (s r : ℝ) (y : Pos d) : Pos d →L[ℝ] ℝ :=
  if ‖y‖ < r then 0 else
    (1 - cut r y) • (-(innerSL ℝ (rieszForce s y))) + rieszPotential s y •
      (-((fderiv ℝ (bump0 : ContDiffBump (0 : Pos d)) (r⁻¹ • y)).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ (Pos d))))

theorem hasFDerivAt_far (s : ℝ) {r : ℝ} (hr : 0 < r) (y : Pos d) :
    HasFDerivAt (fun y => (1 - cut r y) * rieszPotential s y) (dfar s r y) y := by
  unfold dfar
  split_ifs with h
  · refine (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)] with x hx
    rw [mem_ball_zero_iff] at hx
    rw [cut_eq_one hr hx.le, sub_self, zero_mul]
  · have hy : y ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h; exact h hr
    have h1 := ((hasFDerivAt_cut r y).const_sub 1).mul (hasFDerivAt_rieszPotential s hy)
    convert h1 using 1

theorem norm_dfar_le {s σ η r : ℝ} (hs : 0 ≤ s) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖fderiv ℝ (bump0 : ContDiffBump (0 : Pos d)) x‖ ≤ C) (y : Pos d) :
    ‖dfar s r y‖ ≤ (1 + 2 * (1 / s + 1 / η) * C) * r ^ (-σ) * (nearOne (s - σ + η) y + 1) := by
  have hk0 := nearOne_nonneg (d := d) (s - σ + η) y
  have hrs : 0 < r ^ (-σ) := Real.rpow_pos_of_pos hr0 _
  have hCg : 0 ≤ 1 / s + 1 / η := by positivity
  unfold dfar
  split_ifs with h
  · rw [norm_zero]; positivity
  push Not at h
  have hy : y ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; linarith
  have t1 : ‖(1 - cut r y) • (-(innerSL ℝ (rieszForce s y)))‖ ≤
      r ^ (-σ) * (nearOne (s - σ + η) y + 1) := by
    rw [norm_smul, norm_neg, innerSL_apply_norm, norm_rieszForce s hy, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [cut_le_one r y])]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
      (by linarith [cut_nonneg r y])).trans (rpow_le_far hs hσ0 hη.le hr0 hr1 h)
  have t2 : ‖rieszPotential s y • (-((fderiv ℝ (bump0 : ContDiffBump (0 : Pos d)) (r⁻¹ • y)).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ (Pos d))))‖ ≤
      2 * (1 / s + 1 / η) * C * r ^ (-σ) * (nearOne (s - σ + η) y + 1) := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    rcases le_or_gt ‖y‖ (2 * r) with h2 | h2
    · have hg := abs_rieszPotential_le_near hs hσ1 hη hη1 hr0 hr1 h2
      have hd := norm_dcut_le hr0 hC y
      have hpow : (2 * r) ^ (1 - σ) * r⁻¹ ≤ 2 * r ^ (-σ) := by
        rw [Real.mul_rpow (by norm_num) hr0.le, Real.rpow_sub hr0, Real.rpow_one,
          Real.rpow_neg hr0.le]
        have h2s : (2 : ℝ) ^ (1 - σ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 - σ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        have hrσ : 0 ≤ (r ^ σ)⁻¹ := by positivity
        calc 2 ^ (1 - σ) * (r / r ^ σ) * r⁻¹ = 2 ^ (1 - σ) * (r ^ σ)⁻¹ := by
              field_simp
          _ ≤ 2 * (r ^ σ)⁻¹ := mul_le_mul_of_nonneg_right h2s hrσ
      calc |rieszPotential s y| * ‖(fderiv ℝ (bump0 : ContDiffBump (0 : Pos d)) (r⁻¹ • y)).comp
            (r⁻¹ • ContinuousLinearMap.id ℝ (Pos d))‖
          ≤ ((1 / s + 1 / η) * (2 * r) ^ (1 - σ) * (nearOne (s - σ + η) y + 1)) * (C * r⁻¹) :=
            mul_le_mul hg hd (norm_nonneg _) (by positivity)
        _ = (1 / s + 1 / η) * C * (nearOne (s - σ + η) y + 1) * ((2 * r) ^ (1 - σ) * r⁻¹) := by
            ring
        _ ≤ (1 / s + 1 / η) * C * (nearOne (s - σ + η) y + 1) * (2 * r ^ (-σ)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by ring
    · rw [dcut_eq_zero hr0 h2, ContinuousLinearMap.zero_comp, norm_zero, mul_zero]
      positivity
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ r ^ (-σ) * (nearOne (s - σ + η) y + 1) +
        2 * (1 / s + 1 / η) * C * r ^ (-σ) * (nearOne (s - σ + η) y + 1) := add_le_add t1 t2
    _ = _ := by ring

end KineticRiesz.Impl.LaneD.RegularAvg
