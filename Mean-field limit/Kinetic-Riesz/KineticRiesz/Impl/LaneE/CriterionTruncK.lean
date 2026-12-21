module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.Shared.Pos

/-!
# prop:criterion, #localflow (PRD-E-crit-1): the truncated kernel `K^{⟨R⟩}`

`K^{⟨R⟩}(y) = (1 - ψ(R y)) K(y)` with a fixed smooth bump `ψ` (`ψ = 1` on `|y| ≤ 1`, `ψ = 0` for
`|y| ≥ 2`). It equals `K` for `|y| ≥ 2/R`, vanishes for `|y| ≤ 1/R`, is `C¹`, bounded and globally
Lipschitz. Consumed by the truncated `N`-particle flows that replace the local flow on `Ω_N`.
-/

set_option autoImplicit false

@[expose] public section

open Set Metric
open scoped NNReal ContDiff

namespace KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ}

/-- The fixed bump on `Pos d`: `1` on the closed unit ball, `0` outside the ball of radius 2. -/
noncomputable def bump (d : ℕ) : ContDiffBump (0 : Pos d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- Truncated kernel `K^{⟨R⟩}(y) = (1 - ψ(R y)) K(y)`. -/
noncomputable def truncK (R : ℝ) (K : Pos d → Pos d) (y : Pos d) : Pos d :=
  (1 - bump d (R • y)) • K y

theorem bump_mem (y : Pos d) : bump d y ∈ Icc (0 : ℝ) 1 := ⟨(bump d).nonneg, (bump d).le_one⟩

theorem norm_smul_of_pos {R : ℝ} (hR : 0 < R) (y : Pos d) : ‖R • y‖ = R * ‖y‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]

theorem truncK_eq {R : ℝ} (hR : 0 < R) (K : Pos d → Pos d) {y : Pos d} (hy : 2 ≤ R * ‖y‖) :
    truncK R K y = K y := by
  have : bump d (R • y) = 0 := (bump d).zero_of_le_dist (by
    rw [dist_zero_right, norm_smul_of_pos hR]; exact hy)
  simp [truncK, this]

theorem truncK_eq_zero {R : ℝ} (hR : 0 < R) (K : Pos d → Pos d) {y : Pos d} (hy : R * ‖y‖ ≤ 1) :
    truncK R K y = 0 := by
  have : bump d (R • y) = 1 := (bump d).one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right, norm_smul_of_pos hR]; exact hy)
  simp [truncK, this]

theorem truncK_eventually_zero {R : ℝ} (hR : 0 < R) (K : Pos d → Pos d) {y : Pos d}
    (hy : R * ‖y‖ < 1) : truncK R K =ᶠ[nhds y] fun _ => 0 := by
  have hopen : IsOpen {y : Pos d | R * ‖y‖ < 1} :=
    isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  filter_upwards [hopen.mem_nhds hy] with y' hy'
  exact truncK_eq_zero hR K (le_of_lt hy')

theorem hasFDerivAt_bumpComp {R : ℝ} (y : Pos d) :
    HasFDerivAt (fun y : Pos d => 1 - bump d (R • y))
      (-((fderiv ℝ (bump d) (R • y)).comp (R • ContinuousLinearMap.id ℝ (Pos d)))) y := by
  have h1 : HasFDerivAt (fun y : Pos d => R • y) (R • ContinuousLinearMap.id ℝ (Pos d)) y :=
    (hasFDerivAt_id y).const_smul R
  have h2 : HasFDerivAt (bump d) (fderiv ℝ (bump d) (R • y)) (R • y) :=
    ((bump d).contDiff (n := 1).differentiable one_ne_zero (R • y)).hasFDerivAt
  exact (h2.comp y h1).const_sub 1

theorem contDiff_truncK {R : ℝ} (hR : 0 < R) {K : Pos d → Pos d}
    (hK : ContDiffOn ℝ 2 K {0}ᶜ) : ContDiff ℝ 1 (truncK R K) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y = 0
  · subst hy
    exact (contDiffAt_const (c := (0 : Pos d))).congr_of_eventuallyEq
      (truncK_eventually_zero hR K (by simp))
  · have hKy : ContDiffAt ℝ 1 K y :=
      (hK.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by norm_num)
    have hb : ContDiffAt ℝ 1 (fun y : Pos d => 1 - bump d (R • y)) y :=
      contDiffAt_const.sub (((bump d).contDiff (n := 1)).contDiffAt.comp y
        (contDiffAt_id.const_smul R))
    exact hb.smul hKy

theorem kernel_norm_le {s CK : ℝ} {K : Pos d → Pos d} (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    {R : ℝ} (hR : 0 < R) (hR1 : 1 ≤ R) {y : Pos d} (hy : 1 ≤ R * ‖y‖) :
    ‖K y‖ ≤ CK * R ^ (1 + s) ∧ ‖fderiv ℝ K y‖ ≤ CK * R ^ (2 + s) := by
  have hy0 : 0 < ‖y‖ := by
    by_contra h; push Not at h
    have : ‖y‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [this, mul_zero] at hy; linarith
  have hRy : R⁻¹ ≤ ‖y‖ := by rw [inv_le_iff_one_le_mul₀ hR]; linarith
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have hK0 := hKb 0 (Nat.zero_le _)
  have hK1 := hKb 1 (by norm_num)
  simp only [norm_iteratedFDeriv_zero, CharP.cast_eq_zero, add_zero] at hK0
  simp only [norm_iteratedFDeriv_one, Nat.cast_one] at hK1
  have hCK : 0 ≤ CK := by
    by_cases h1 : ‖y‖ ≤ 1
    · have := (norm_nonneg _).trans (hK0.1 y hy0 h1)
      exact nonneg_of_mul_nonneg_left this (by positivity)
    · exact (norm_nonneg _).trans (hK0.2 y (le_of_not_ge h1))
  have hRp : ∀ a : ℝ, 0 ≤ a → 1 ≤ R ^ a := fun a ha => Real.one_le_rpow hR1 ha
  have hinv : ∀ a : ℝ, 0 ≤ a → ‖y‖ ^ (-a) ≤ R ^ a := by
    intro a ha
    calc ‖y‖ ^ (-a) ≤ (R⁻¹) ^ (-a) := Real.rpow_le_rpow_of_nonpos hRi hRy (by linarith)
      _ = R ^ a := by rw [Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, neg_neg]
  by_cases h1 : ‖y‖ ≤ 1
  · refine ⟨(hK0.1 y hy0 h1).trans (mul_le_mul_of_nonneg_left (hinv _ (by linarith)) hCK), ?_⟩
    refine (hK1.1 y hy0 h1).trans (mul_le_mul_of_nonneg_left ?_ hCK)
    have := hinv (2 + s) (by linarith)
    convert this using 2; ring
  · push Not at h1
    exact ⟨(hK0.2 y h1.le).trans (le_mul_of_one_le_right hCK (hRp _ (by linarith))),
      (hK1.2 y h1.le).trans (le_mul_of_one_le_right hCK (hRp _ (by linarith)))⟩

theorem exists_bound_truncK {s CK : ℝ} {K : Pos d → Pos d} (hKb : KernelBounds s CK K)
    (hs : 0 ≤ s) {R : ℝ} (hR1 : 1 ≤ R) : ∃ B : ℝ, ∀ y, ‖truncK R K y‖ ≤ B := by
  have hR : 0 < R := zero_lt_one.trans_le hR1
  refine ⟨max 0 (CK * R ^ (1 + s)), fun y => ?_⟩
  by_cases hy : 1 ≤ R * ‖y‖
  · have hb := bump_mem (R • y)
    calc ‖truncK R K y‖ = |1 - bump d (R • y)| * ‖K y‖ := by
          rw [truncK, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖K y‖ := by
          gcongr; rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
      _ ≤ max 0 (CK * R ^ (1 + s)) := by
          rw [one_mul]; exact (kernel_norm_le hKb hs hR hR1 hy).1.trans (le_max_right _ _)
  · rw [truncK_eq_zero hR K (le_of_lt (not_le.1 hy)), norm_zero]; exact le_max_left _ _

theorem exists_lipschitz_truncK {s CK : ℝ} {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s) {R : ℝ} (hR1 : 1 ≤ R) :
    ∃ L : ℝ≥0, LipschitzWith L (truncK R K) := by
  have hR : 0 < R := zero_lt_one.trans_le hR1
  obtain ⟨Mψ, hMψ0, hMψ⟩ := (bump d).hasCompactSupport.exists_bound_iteratedFDeriv
    ((bump d).contDiff (n := (⊤ : ℕ∞))) 1
  have hMψ' : ∀ y, ‖fderiv ℝ (bump d) y‖ ≤ Mψ := fun y => by
    have := hMψ 1 le_rfl y; rwa [norm_iteratedFDeriv_one] at this
  set C : ℝ := max 0 (CK * R ^ (2 + s) + R * Mψ * (CK * R ^ (1 + s))) with hC
  have hdiff : Differentiable ℝ (truncK R K) :=
    (contDiff_truncK hR hK2).differentiable one_ne_zero
  refine ⟨Real.toNNReal C, lipschitzWith_of_nnnorm_fderiv_le hdiff fun y => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  refine le_trans ?_ (Real.le_coe_toNNReal C)
  by_cases hy : 1 ≤ R * ‖y‖
  · have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
    have hKd : HasFDerivAt K (fderiv ℝ K y) y :=
      ((hK2.contDiffAt (isOpen_compl_singleton.mem_nhds hy0)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hF : HasFDerivAt (truncK R K) _ y := (hasFDerivAt_bumpComp (R := R) y).smul hKd
    rw [hF.fderiv]
    obtain ⟨hK0, hK1⟩ := kernel_norm_le hKb hs hR hR1 hy
    have hb := bump_mem (R • y)
    have hg : |1 - bump d (R • y)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
    have hDg : ‖-((fderiv ℝ (bump d) (R • y)).comp (R • ContinuousLinearMap.id ℝ (Pos d)))‖ ≤
        R * Mψ := by
      rw [norm_neg]
      calc _ ≤ ‖fderiv ℝ (bump d) (R • y)‖ * ‖R • ContinuousLinearMap.id ℝ (Pos d)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Mψ * R := by
            refine mul_le_mul (hMψ' _) ?_ (norm_nonneg _) hMψ0
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
            exact mul_le_of_le_one_right hR.le ContinuousLinearMap.norm_id_le
        _ = R * Mψ := mul_comm _ _
    calc _ ≤ ‖(1 - bump d (R • y)) • fderiv ℝ K y‖ +
          ‖(-((fderiv ℝ (bump d) (R • y)).comp
            (R • ContinuousLinearMap.id ℝ (Pos d)))).smulRight (K y)‖ := norm_add_le _ _
      _ ≤ 1 * (CK * R ^ (2 + s)) + R * Mψ * (CK * R ^ (1 + s)) := by
          rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
          gcongr
      _ ≤ C := by rw [one_mul]; exact le_max_right _ _
  · rw [(truncK_eventually_zero hR K (not_le.1 hy)).fderiv_eq, fderiv_fun_const, Pi.zero_apply,
      norm_zero]
    exact le_max_left _ _

end KineticRiesz.Impl.LaneE.Criterion
