module

public import KineticRiesz.Impl.LaneE.X5aMoll
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# th:main approximation chain, X5a.4 (source l.9182-9192)

"Compose with a smooth function `ζ_j` with `ζ_j(0)=0` and derivative between zero and one, zero up to
zero and one from `1/j` onwards. Multiply by a smooth radial cutoff between zero and one, equal to one
on the ball of radius `j` and zero outside the ball of radius `2j`." The result is
`u_j = χ_j · ζ_j(m_j)`. This file proves that `u_j` is smooth, compactly supported, invariant and
nonnegative, that `u_j ≤ g`, and that `u_j ≥ h_j − 3/j` on the ball of radius `j`.

`ζ_j r = ∫_0^r smoothTransition (j s) ds`. The cutoff `χ_j` is the product of two Euclidean-radial
factors in `x` and `v`; it equals one on `‖z‖ ≤ j` (product norm) and vanishes off `‖z‖ ≤ 2j`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5a

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### `ζ_j` -/

/-- `ζ_j r = ∫_0^r smoothTransition (j s) ds`. -/
noncomputable def zetaF (j r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, Real.smoothTransition (j * s)

theorem continuous_stj (j : ℝ) : Continuous fun s : ℝ => Real.smoothTransition (j * s) :=
  Real.smoothTransition.continuous.comp (continuous_const.mul continuous_id)

theorem hasDerivAt_zetaF (j r : ℝ) : HasDerivAt (zetaF j) (Real.smoothTransition (j * r)) r :=
  ((continuous_stj j).integral_hasStrictDerivAt 0 r).hasDerivAt

theorem deriv_zetaF (j : ℝ) : deriv (zetaF j) = fun r => Real.smoothTransition (j * r) :=
  funext fun r => (hasDerivAt_zetaF j r).deriv

theorem differentiable_zetaF (j : ℝ) : Differentiable ℝ (zetaF j) :=
  fun r => (hasDerivAt_zetaF j r).differentiableAt

theorem contDiff_zetaF (j : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (zetaF j) := by
  rw [contDiff_infty_iff_deriv, deriv_zetaF]
  exact ⟨differentiable_zetaF j,
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)⟩

theorem lipschitzWith_zetaF (j : ℝ) : LipschitzWith 1 (zetaF j) := by
  refine lipschitzWith_of_nnnorm_deriv_le (differentiable_zetaF j) fun r => ?_
  rw [deriv_zetaF, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _), NNReal.coe_one]
  exact Real.smoothTransition.le_one _

theorem zetaF_of_nonpos {j : ℝ} (hj : 0 ≤ j) {r : ℝ} (hr : r ≤ 0) : zetaF j r = 0 := by
  have : ∀ s ∈ uIcc (0 : ℝ) r, Real.smoothTransition (j * s) = 0 := fun s hs => by
    rw [uIcc_of_ge hr] at hs
    exact Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hj hs.2)
  rw [zetaF, intervalIntegral.integral_congr this, intervalIntegral.integral_zero]

theorem zetaF_nonneg {j : ℝ} (hj : 0 ≤ j) (r : ℝ) : 0 ≤ zetaF j r := by
  rcases le_total r 0 with hr | hr
  · rw [zetaF_of_nonpos hj hr]
  · exact intervalIntegral.integral_nonneg hr fun s _ => Real.smoothTransition.nonneg _

theorem zetaF_le {j : ℝ} (hj : 0 ≤ j) (r : ℝ) : zetaF j r ≤ max r 0 := by
  rcases le_total r 0 with hr | hr
  · rw [zetaF_of_nonpos hj hr]; exact le_max_right _ _
  · have h := (lipschitzWith_zetaF j).dist_le_mul r 0
    rw [zetaF_of_nonpos hj le_rfl, NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_zero,
      sub_zero, abs_of_nonneg (zetaF_nonneg hj r), abs_of_nonneg hr] at h
    exact h.trans (le_max_left _ _)

theorem sub_le_zetaF {j : ℝ} (hj : 0 < j) (r : ℝ) : r - 1 / j ≤ zetaF j r := by
  rcases le_total r (1 / j) with hr | hr
  · exact (sub_nonpos.2 hr).trans (zetaF_nonneg hj.le r)
  · have hi : ∀ a b : ℝ, IntervalIntegrable (fun s => Real.smoothTransition (j * s)) volume a b :=
      fun a b => (continuous_stj j).intervalIntegrable a b
    have hsplit : zetaF j r = (∫ s in (0 : ℝ)..1 / j, Real.smoothTransition (j * s)) +
        ∫ s in 1 / j..r, Real.smoothTransition (j * s) :=
      (intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / j)) (hi (1 / j) r)).symm
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..1 / j, Real.smoothTransition (j * s) :=
      intervalIntegral.integral_nonneg (by positivity) fun s _ => Real.smoothTransition.nonneg _
    have h2 : (∫ s in 1 / j..r, Real.smoothTransition (j * s)) = ∫ s in 1 / j..r, (1 : ℝ) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le hr] at hs
        refine Real.smoothTransition.one_of_one_le ?_
        have := mul_le_mul_of_nonneg_left hs.1 hj.le
        rwa [mul_one_div_cancel hj.ne'] at this
    rw [hsplit, h2, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith

/-! ### The cutoff `χ_j` -/

/-- `ψ t = smoothTransition ((4 - t)/3)`: one for `t ≤ 1`, zero for `t ≥ 4`. -/
noncomputable def psiC (t : ℝ) : ℝ := Real.smoothTransition ((4 - t) / 3)

theorem psiC_nonneg (t : ℝ) : 0 ≤ psiC t := Real.smoothTransition.nonneg _

theorem psiC_le_one (t : ℝ) : psiC t ≤ 1 := Real.smoothTransition.le_one _

theorem psiC_of_le {t : ℝ} (ht : t ≤ 1) : psiC t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem psiC_of_ge {t : ℝ} (ht : 4 ≤ t) : psiC t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

theorem contDiff_psiC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) psiC :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- `χ_j z = ψ(|x|²/j²) ψ(|v|²/j²)`. -/
noncomputable def cutJ (j : ℝ) (z : Phase d) : ℝ :=
  psiC (‖z.1‖ ^ 2 / j ^ 2) * psiC (‖z.2‖ ^ 2 / j ^ 2)

theorem cutJ_nonneg (j : ℝ) (z : Phase d) : 0 ≤ cutJ j z :=
  mul_nonneg (psiC_nonneg _) (psiC_nonneg _)

theorem cutJ_le_one (j : ℝ) (z : Phase d) : cutJ j z ≤ 1 :=
  (mul_le_mul (psiC_le_one _) (psiC_le_one _) (psiC_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem contDiff_cutJ (j : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutJ (d := d) j) :=
  (contDiff_psiC.comp (((contDiff_norm_sq ℝ).comp contDiff_fst).div_const _)).mul
    (contDiff_psiC.comp (((contDiff_norm_sq ℝ).comp contDiff_snd).div_const _))

theorem psiC_norm_sq_of_le {j : ℝ} (hj : 0 < j) {x : Pos d} (hx : ‖x‖ ≤ j) :
    psiC (‖x‖ ^ 2 / j ^ 2) = 1 :=
  psiC_of_le (by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2)

theorem psiC_norm_sq_of_gt {j : ℝ} (hj : 0 < j) {x : Pos d} (hx : 2 * j < ‖x‖) :
    psiC (‖x‖ ^ 2 / j ^ 2) = 0 :=
  psiC_of_ge (by
    rw [le_div_iff₀ (by positivity)]
    nlinarith)

theorem cutJ_of_le {j : ℝ} (hj : 0 < j) {z : Phase d} (hz : ‖z‖ ≤ j) : cutJ j z = 1 := by
  rw [Prod.norm_def, max_le_iff] at hz
  rw [cutJ, psiC_norm_sq_of_le hj hz.1, psiC_norm_sq_of_le hj hz.2, mul_one]

theorem cutJ_of_gt {j : ℝ} (hj : 0 < j) {z : Phase d} (hz : 2 * j < ‖z‖) : cutJ j z = 0 := by
  rw [Prod.norm_def, lt_max_iff] at hz
  rcases hz with h | h
  · rw [cutJ, psiC_norm_sq_of_gt hj h, zero_mul]
  · rw [cutJ, psiC_norm_sq_of_gt hj h, mul_zero]

theorem cutJ_phaseRotation (j : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (α : Fin q → ℝ) (z : Phase d) :
    cutJ j (phaseRotation q hq α z) = cutJ j z := by
  simp only [cutJ, phaseRotation, LaneF.norm_planeRotation]

/-! ### X5a.4: `u_j = χ_j · ζ_j(m_j)` -/

/-- The approximation `u_j` of l.9182-9188, for the representative `g` and real index `j > 0`. -/
noncomputable def uApprox (g : Phase d → ℝ) (j : ℝ) (z : Phase d) : ℝ :=
  cutJ j z * zetaF j (mSm g j z)

section uApprox

variable {g : Phase d → ℝ} {j : ℝ}

theorem contDiff_uApprox (hg : ∀ z, 0 ≤ g z) (hj : 0 < j) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uApprox g j) :=
  (contDiff_cutJ j).mul ((contDiff_zetaF j).comp (contDiff_mSm hg hj))

theorem hasCompactSupport_uApprox (hj : 0 < j) : HasCompactSupport (uApprox g j) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) (2 * j)) fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    rw [uApprox, cutJ_of_gt hj hz, zero_mul]

theorem uApprox_phaseRotation {q : ℕ} {hq : 2 * q ≤ d} (hg : ∀ z, 0 ≤ g z) (hj : 0 < j)
    (hinv : ∀ α z, g (phaseRotation q hq α z) = g z) (α : Fin q → ℝ) (z : Phase d) :
    uApprox g j (phaseRotation q hq α z) = uApprox g j z := by
  simp only [uApprox, cutJ_phaseRotation, mSm_phaseRotation hg hj hinv]

theorem uApprox_nonneg (hj : 0 < j) (z : Phase d) : 0 ≤ uApprox g j z :=
  mul_nonneg (cutJ_nonneg j z) (zetaF_nonneg hj.le _)

theorem uApprox_le_infConv (hg : ∀ z, 0 ≤ g z) (hj : 0 < j) (z : Phase d) :
    uApprox g j z ≤ infConv g j z := by
  have h1 : zetaF j (mSm g j z) ≤ infConv g j z :=
    (zetaF_le hj.le _).trans (max_le (mSm_le hg hj z) (infConv_nonneg hg hj.le z))
  calc uApprox g j z ≤ 1 * zetaF j (mSm g j z) :=
        mul_le_mul_of_nonneg_right (cutJ_le_one j z) (zetaF_nonneg hj.le _)
    _ ≤ infConv g j z := by rw [one_mul]; exact h1

theorem uApprox_le (hg : ∀ z, 0 ≤ g z) (hj : 0 < j) (z : Phase d) : uApprox g j z ≤ g z :=
  (uApprox_le_infConv hg hj z).trans (infConv_le_self hg hj.le z)

/-- `1_{|z| ≤ j} (h_j z − 3/j) ≤ u_j z` (l.9192). -/
theorem le_uApprox (hg : ∀ z, 0 ≤ g z) (hj : 0 < j) {z : Phase d} (hz : ‖z‖ ≤ j) :
    infConv g j z - 3 / j ≤ uApprox g j z := by
  rw [uApprox, cutJ_of_le hj hz, one_mul]
  have h1 := le_mSm hg hj z
  have h2 := sub_le_zetaF hj (mSm g j z)
  have : 3 / j = 2 / j + 1 / j := by ring
  linarith

end uApprox

end KineticRiesz.Impl.LaneE.X5a
