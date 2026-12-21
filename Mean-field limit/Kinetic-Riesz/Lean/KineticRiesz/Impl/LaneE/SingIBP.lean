module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneH.FieldOffSupport
public import KineticRiesz.Impl.LaneH.KernelField
public import KineticRiesz.Impl.LaneD.FieldConv

/-!
# B2 / N6-F (route L, PRD-37): integration by parts against a singular kernel

Let `k : ℝ^d → F` be `C¹` off the origin, with `k` and `Dk` locally integrable and
`‖k(y)‖ ≤ C |y|^{-a}` for `0 < |y| ≤ 1`, where `0 ≤ a` and `a + 1 < d`. Then for every
`φ ∈ C¹_c` and every direction `e`,
`∫ (Dφ(y) e) • k(y) dy = - ∫ φ(y) • (Dk(y) e) dy`.

Proof: cut `k` off near `0` with `ψ_ε = 1 - b(·/ε)` (`b` a bump, `1` on `B_1`, `0` off `B_2`),
apply Mathlib's whole-space integration by parts to the `C¹` function `ψ_ε k`, and let `ε → 0`
by dominated convergence. The boundary term is `≤ ‖φ‖∞ (M/ε) C ε^{-a} |B_{2ε}| = O(ε^{d-a-1})`.

Consumers: `rieszFieldSmooth = K ⋆ ρ` (X5b) and the field-gradient bound N6-F(ii) (`s < d - 2`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.SingIBP

open Set MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal Convolution

variable {d : ℕ}

/-! ### The cutoff -/

/-- The fixed bump: `1` on the closed unit ball, `0` off the ball of radius `2`. -/
noncomputable def sbump (d : ℕ) : ContDiffBump (0 : Pos d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff `ψ_ε(y) = 1 - b(y / ε)`. -/
noncomputable def cutε (ε : ℝ) (y : Pos d) : ℝ := 1 - sbump d (ε⁻¹ • y)

theorem contDiff_sbump (d : ℕ) : ContDiff ℝ 1 (sbump d) :=
  (sbump d).contDiff (n := 1)

theorem contDiff_cutε (ε : ℝ) : ContDiff ℝ 1 (cutε (d := d) ε) :=
  contDiff_const.sub ((contDiff_sbump d).comp (contDiff_const_smul _))

theorem continuous_cutε (ε : ℝ) : Continuous (cutε (d := d) ε) := (contDiff_cutε ε).continuous

theorem cutε_eq_zero {ε : ℝ} (hε : 0 < ε) {y : Pos d} (hy : ‖y‖ ≤ ε) : cutε ε y = 0 := by
  have h : ε⁻¹ • y ∈ closedBall (0 : Pos d) (sbump d).rIn := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    show ε⁻¹ * ‖y‖ ≤ 1
    rw [inv_mul_le_iff₀ hε]; linarith
  simp [cutε, (sbump d).one_of_mem_closedBall h]

theorem cutε_eq_one {ε : ℝ} (hε : 0 < ε) {y : Pos d} (hy : 2 * ε ≤ ‖y‖) : cutε ε y = 1 := by
  have h : (sbump d).rOut ≤ dist (ε⁻¹ • y) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    show (2 : ℝ) ≤ ε⁻¹ * ‖y‖
    rw [le_inv_mul_iff₀ hε]; linarith
  simp [cutε, (sbump d).zero_of_le_dist h]

theorem cutε_nonneg (ε : ℝ) (y : Pos d) : 0 ≤ cutε ε y := by
  have := (sbump d).le_one (x := ε⁻¹ • y); simp only [cutε]; linarith

theorem cutε_le_one (ε : ℝ) (y : Pos d) : cutε ε y ≤ 1 := by
  have := (sbump d).nonneg (x := ε⁻¹ • y); simp only [cutε]; linarith

theorem abs_cutε_le_one (ε : ℝ) (y : Pos d) : |cutε ε y| ≤ 1 := by
  rw [abs_of_nonneg (cutε_nonneg ε y)]; exact cutε_le_one ε y

theorem exists_bound_fderiv_sbump (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖fderiv ℝ (sbump d) z‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((contDiff_sbump d).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((sbump d).hasCompactSupport.fderiv ℝ)
  exact ⟨max M 0, le_max_right _ _, fun z => (hM z).trans (le_max_left _ _)⟩

theorem hasFDerivAt_cutε (ε : ℝ) (y : Pos d) :
    HasFDerivAt (cutε ε)
      (-((fderiv ℝ (sbump d) (ε⁻¹ • y)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (Pos d)))) y := by
  have hb : DifferentiableAt ℝ (sbump d) (ε⁻¹ • y) :=
    (contDiff_sbump d).differentiable one_ne_zero _
  have hs : HasFDerivAt (fun y : Pos d => ε⁻¹ • y) (ε⁻¹ • ContinuousLinearMap.id ℝ (Pos d)) y :=
    (hasFDerivAt_id y).const_smul ε⁻¹
  exact (hb.hasFDerivAt.comp y hs).const_sub 1

theorem norm_fderiv_cutε_le {ε : ℝ} (hε : 0 < ε) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ (sbump d) z‖ ≤ M)
    (y : Pos d) : ‖fderiv ℝ (cutε ε) y‖ ≤ M * ε⁻¹ := by
  rw [(hasFDerivAt_cutε ε y).fderiv, norm_neg]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖ε⁻¹ • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ ε⁻¹ := by
    refine (norm_smul_le ε⁻¹ (ContinuousLinearMap.id ℝ (Pos d))).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    calc ε⁻¹ * ‖ContinuousLinearMap.id ℝ (Pos d)‖ ≤ ε⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (inv_nonneg.2 hε.le)
      _ = ε⁻¹ := mul_one _
  exact mul_le_mul (hM _) h1 (norm_nonneg _) ((norm_nonneg _).trans (hM 0))

theorem fderiv_cutε_eq_zero {ε : ℝ} (hε : 0 < ε) {y : Pos d} (hy : ‖y‖ < ε ∨ 2 * ε < ‖y‖) :
    fderiv ℝ (cutε ε) y = 0 := by
  rcases hy with hy | hy
  · have h : cutε ε =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      exact cutε_eq_zero hε (le_of_lt hz)
    rw [h.fderiv_eq]; simp
  · have h : cutε ε =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact cutε_eq_one hε (le_of_lt hz)
    rw [h.fderiv_eq]; simp

/-! ### The cut kernel -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_cut_smul {k : Pos d → F} (hk : ContDiffOn ℝ 1 k {0}ᶜ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (fun y => cutε ε y • k y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : Pos d) hε] with z hz
    rw [mem_ball_zero_iff] at hz
    simp [cutε_eq_zero hε hz.le]
  · exact (contDiff_cutε ε).contDiffAt.smul
      (hk.contDiffAt (isOpen_compl_singleton.mem_nhds hy))

theorem fderiv_cut_smul_apply {k : Pos d → F} (hk : ContDiffOn ℝ 1 k {0}ᶜ) (ε : ℝ) {y : Pos d}
    (hy : y ≠ 0) (e : Pos d) :
    fderiv ℝ (fun z => cutε ε z • k z) y e =
      fderiv ℝ (cutε ε) y e • k y + cutε ε y • fderiv ℝ k y e := by
  have hkd : DifferentiableAt ℝ k y :=
    (hk.differentiableOn one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hy)
  have hcd : DifferentiableAt ℝ (cutε ε) y := (hasFDerivAt_cutε ε y).differentiableAt
  have h : HasFDerivAt (fun z => cutε ε z • k z) _ y := hcd.hasFDerivAt.smul hkd.hasFDerivAt
  rw [h.fderiv]
  simp [add_comm]

/-! ### Small facts -/

theorem ae_ne_zero (hd : 1 ≤ d) : ∀ᵐ y : Pos d, y ≠ 0 := by
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  exact ae_iff.2 (by simp [measure_singleton])

theorem measureReal_closedBall_zero (r : ℝ) (hr : 0 ≤ r) :
    volume.real (closedBall (0 : Pos d) r) = r ^ d * volume.real (ball (0 : Pos d) 1) := by
  rw [measureReal_def, Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _), measureReal_def]

/-- `ε_n = 1/(n+1)/2`, so that `2 ε_n ≤ 1`. -/
noncomputable def epsSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) / 2

theorem epsSeq_pos (n : ℕ) : 0 < epsSeq n := by unfold epsSeq; positivity

theorem two_mul_epsSeq_le (n : ℕ) : 2 * epsSeq n ≤ 1 := by
  unfold epsSeq
  have h : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith

theorem tendsto_epsSeq : Tendsto epsSeq atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  rw [zero_div] at h
  exact h

/-- The cut sequence converges to the identity off the origin. -/
theorem eventually_cutε_eq_one {y : Pos d} (hy : y ≠ 0) :
    ∀ᶠ n in atTop, cutε (epsSeq n) y = 1 := by
  have hpos : 0 < ‖y‖ / 2 := by have := norm_pos_iff.2 hy; positivity
  filter_upwards [(tendsto_order.1 tendsto_epsSeq).2 _ hpos] with n hn
  exact cutε_eq_one (epsSeq_pos n) (by linarith)

/-! ### The boundary term -/

/-- Pointwise bound on the boundary term. -/
theorem norm_boundary_le {k : Pos d → F} {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hkb : ∀ y : Pos d, y ≠ 0 → ‖y‖ ≤ 1 → ‖k y‖ ≤ C * ‖y‖ ^ (-a))
    {φ : Pos d → ℝ} {P : ℝ} (hP : ∀ y, |φ y| ≤ P) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ (sbump d) z‖ ≤ M) (e : Pos d) {ε : ℝ} (hε : 0 < ε) (hε1 : 2 * ε ≤ 1)
    (y : Pos d) :
    ‖φ y • (fderiv ℝ (cutε ε) y e • k y)‖ ≤
      (closedBall (0 : Pos d) (2 * ε)).indicator
        (fun _ => P * (M * ε⁻¹ * ‖e‖) * (C * ε ^ (-a))) y := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0)
  by_cases hin : ε ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ε
  · have hy0 : y ≠ 0 := norm_pos_iff.1 (hε.trans_le hin.1)
    rw [indicator_of_mem (mem_closedBall_zero_iff.2 hin.2)]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |fderiv ℝ (cutε ε) y e| ≤ M * ε⁻¹ * ‖e‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (cutε ε) y).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_cutε_le hε hM y) (norm_nonneg _))
    have h2 : ‖k y‖ ≤ C * ε ^ (-a) :=
      (hkb y hy0 (hin.2.trans hε1)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hε hin.1 (by linarith)) hC)
    have h3 : 0 ≤ M * ε⁻¹ * ‖e‖ := by positivity
    calc |φ y| * (|fderiv ℝ (cutε ε) y e| * ‖k y‖)
        ≤ P * ((M * ε⁻¹ * ‖e‖) * (C * ε ^ (-a))) :=
          mul_le_mul (hP y) (mul_le_mul h1 h2 (norm_nonneg _) h3)
            (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hP0
      _ = P * (M * ε⁻¹ * ‖e‖) * (C * ε ^ (-a)) := by ring
  · have hz : fderiv ℝ (cutε ε) y = 0 := by
      refine fderiv_cutε_eq_zero hε ?_
      by_contra h
      push Not at h
      exact hin ⟨h.1, h.2⟩
    have h0 : ‖φ y • ((0 : Pos d →L[ℝ] ℝ) e • k y)‖ = 0 := by simp
    rw [hz, h0]
    refine indicator_nonneg (fun _ _ => ?_) _
    have : 0 ≤ ε ^ (-a) := Real.rpow_nonneg hε.le _
    positivity

/-- The integral of the boundary bound is `O(ε^{d-a-1})`. -/
theorem integral_boundary_bound {a C P M : ℝ} (e : Pos d) {ε : ℝ} (hε : 0 < ε) :
    ∫ y, (closedBall (0 : Pos d) (2 * ε)).indicator
        (fun _ => P * (M * ε⁻¹ * ‖e‖) * (C * ε ^ (-a))) y =
      (P * M * ‖e‖ * C * 2 ^ d * volume.real (ball (0 : Pos d) 1)) *
        ε ^ ((d : ℝ) - a - 1) := by
  rw [integral_indicator_const _ measurableSet_closedBall,
    measureReal_closedBall_zero _ (by linarith), smul_eq_mul]
  have hpow : ε⁻¹ * ε ^ (-a) * ε ^ d =
      ε ^ ((d : ℝ) - a - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_add hε, ← Real.rpow_add hε]
    congr 1; ring
  rw [mul_pow]
  linear_combination (P * M * ‖e‖ * C * 2 ^ d * volume.real (ball (0 : Pos d) 1)) * hpow

theorem tendsto_boundary_bound {a : ℝ} (had : a + 1 < d) (K0 : ℝ) :
    Tendsto (fun n => K0 * epsSeq n ^ ((d : ℝ) - a - 1)) atTop (𝓝 0) := by
  have hp : 0 < (d : ℝ) - a - 1 := by linarith
  have h := ((Real.continuousAt_rpow_const 0 ((d : ℝ) - a - 1) (Or.inr hp.le)).tendsto.comp
    tendsto_epsSeq).const_mul K0
  rw [Real.zero_rpow hp.ne', mul_zero] at h
  exact h

/-! ### The generic singular integration by parts -/

/-- **Singular integration by parts.** `∫ (Dφ e) • k = - ∫ φ • (Dk e)` for `φ ∈ C¹_c` and a kernel `k`
that is `C¹` off the origin, with `k, Dk` locally integrable and `‖k(y)‖ ≤ C |y|^{-a}` near `0`,
`0 ≤ a`, `a + 1 < d`. -/
theorem integral_fderiv_smul_sing {k : Pos d → F} (hk : ContDiffOn ℝ 1 k {0}ᶜ)
    (hkI : LocallyIntegrable k) (hDkI : LocallyIntegrable (fderiv ℝ k))
    {a C : ℝ} (ha : 0 ≤ a) (had : a + 1 < d)
    (hkb : ∀ y : Pos d, y ≠ 0 → ‖y‖ ≤ 1 → ‖k y‖ ≤ C * ‖y‖ ^ (-a))
    {φ : Pos d → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (e : Pos d) :
    ∫ y, fderiv ℝ φ y e • k y = -∫ y, φ y • fderiv ℝ k y e := by
  have hd : 1 ≤ d := by
    have : (1 : ℝ) < d := by linarith
    exact_mod_cast this.le
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hkb' : ∀ y : Pos d, y ≠ 0 → ‖y‖ ≤ 1 → ‖k y‖ ≤ C' * ‖y‖ ^ (-a) := fun y hy h1 =>
    (hkb y hy h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨M, hM0, hM⟩ := exists_bound_fderiv_sbump d
  obtain ⟨P, hP⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hP' : ∀ y, |φ y| ≤ P := fun y => by rw [← Real.norm_eq_abs]; exact hP y
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hDφc : Continuous fun y => fderiv ℝ φ y e :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDφcs : HasCompactSupport fun y => fderiv ℝ φ y e :=
    (hφc.fderiv ℝ).comp_left (g := fun L : Pos d →L[ℝ] ℝ => L e) (by simp)
  have hkm : AEStronglyMeasurable k volume := hkI.aestronglyMeasurable
  have hDkm : AEStronglyMeasurable (fun y => fderiv ℝ k y e) volume :=
    (ContinuousLinearMap.apply ℝ F e).continuous.comp_aestronglyMeasurable
      hDkI.aestronglyMeasurable
  have hne := ae_ne_zero (d := d) hd
  -- the cut kernels
  set kc : ℕ → Pos d → F := fun n y => cutε (epsSeq n) y • k y with hkc
  have hkcC : ∀ n, ContDiff ℝ 1 (kc n) := fun n => contDiff_cut_smul hk (epsSeq_pos n)
  -- (1) integration by parts at fixed `n`
  have hId : ∀ n, ∫ y, φ y • fderiv ℝ (kc n) y e = -∫ y, fderiv ℝ φ y e • kc n y := by
    intro n
    have hkcc : Continuous (kc n) := (hkcC n).continuous
    have hDkcc : Continuous fun y => fderiv ℝ (kc n) y e :=
      ((hkcC n).continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable ?_ ?_ ?_ ?_ ?_
    · exact (hDφc.smul hkcc).integrable_of_hasCompactSupport (hDφcs.smul_right)
    · exact (hφ.continuous.smul hDkcc).integrable_of_hasCompactSupport (hφc.smul_right)
    · exact (hφ.continuous.smul hkcc).integrable_of_hasCompactSupport (hφc.smul_right)
    · exact fun y _ => hφd y
    · exact fun y _ => (hkcC n).differentiable one_ne_zero y
  -- (2) the two pieces of `φ • D(kc) e`
  set A : ℕ → Pos d → F := fun n y => φ y • (fderiv ℝ (cutε (epsSeq n)) y e • k y) with hA
  set B : ℕ → Pos d → F := fun n y => φ y • (cutε (epsSeq n) y • fderiv ℝ k y e) with hB
  have hsplit : ∀ n, (fun y => φ y • fderiv ℝ (kc n) y e) =ᵐ[volume] fun y => A n y + B n y := by
    intro n
    filter_upwards [hne] with y hy
    simp only [hkc, hA, hB]
    rw [fderiv_cut_smul_apply hk _ hy, smul_add]
  have hAm : ∀ n, AEStronglyMeasurable (A n) volume := fun n =>
    hφ.continuous.aestronglyMeasurable.smul
      ((((contDiff_cutε (epsSeq n)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).aestronglyMeasurable.smul hkm)
  have hAb := fun n => norm_boundary_le (F := F) ha hC'0 hkb' hP' hM e (epsSeq_pos n)
    (two_mul_epsSeq_le n)
  have hAint : ∀ n, Integrable (A n) := fun n =>
    Integrable.mono' ((continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
        measurableSet_closedBall) (hAm n)
      (ae_of_all _ (hAb n))
  have hBbound : Integrable fun y => ‖φ y • fderiv ℝ k y‖ * ‖e‖ :=
    (hDkI.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc).norm.mul_const _
  have hBle : ∀ n y, ‖B n y‖ ≤ ‖φ y • fderiv ℝ k y‖ * ‖e‖ := by
    intro n y
    simp only [hB, norm_smul, Real.norm_eq_abs]
    have h1 := abs_cutε_le_one (epsSeq n) y
    have h2 := (fderiv ℝ k y).le_opNorm e
    calc |φ y| * (|cutε (epsSeq n) y| * ‖fderiv ℝ k y e‖)
        ≤ |φ y| * (1 * (‖fderiv ℝ k y‖ * ‖e‖)) := by gcongr
      _ = |φ y| * ‖fderiv ℝ k y‖ * ‖e‖ := by ring
  have hBm : ∀ n, AEStronglyMeasurable (B n) volume := fun n =>
    hφ.continuous.aestronglyMeasurable.smul
      ((continuous_cutε (epsSeq n)).aestronglyMeasurable.smul hDkm)
  have hBint : ∀ n, Integrable (B n) := fun n =>
    hBbound.mono' (hBm n) (ae_of_all _ (hBle n))
  -- (3) limits
  have hlimA : Tendsto (fun n => ∫ y, A n y) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_boundary_bound had
      (P * M * ‖e‖ * C' * 2 ^ d * volume.real (ball (0 : Pos d) 1)))
    rw [← integral_boundary_bound e (epsSeq_pos n)]
    exact norm_integral_le_of_norm_le ((continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
        measurableSet_closedBall)
      (ae_of_all _ (hAb n))
  have hlimB : Tendsto (fun n => ∫ y, B n y) atTop (𝓝 (∫ y, φ y • fderiv ℝ k y e)) := by
    refine tendsto_integral_of_dominated_convergence _ hBm hBbound
      (fun n => ae_of_all _ (hBle n)) ?_
    filter_upwards [hne] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cutε_eq_one hy] with n hn
    simp [hB, hn]
  have hLbound : Integrable fun y => ‖fderiv ℝ φ y e • k y‖ :=
    (hkI.integrable_smul_left_of_hasCompactSupport hDφc hDφcs).norm
  have hlimL : Tendsto (fun n => ∫ y, fderiv ℝ φ y e • kc n y) atTop
      (𝓝 (∫ y, fderiv ℝ φ y e • k y)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hLbound
      (fun n => ae_of_all _ fun y => ?_) ?_
    · exact hDφc.aestronglyMeasurable.smul
        ((continuous_cutε (epsSeq n)).aestronglyMeasurable.smul hkm)
    · simp only [hkc, norm_smul, Real.norm_eq_abs]
      have h1 := abs_cutε_le_one (epsSeq n) y
      calc |fderiv ℝ φ y e| * (|cutε (epsSeq n) y| * ‖k y‖)
          ≤ |fderiv ℝ φ y e| * (1 * ‖k y‖) := by gcongr
        _ = |fderiv ℝ φ y e| * ‖k y‖ := by ring
    · filter_upwards [hne] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_cutε_eq_one hy] with n hn
      simp [hkc, hn]
  -- (4) combine
  have hEq : ∀ n, (∫ y, A n y) + ∫ y, B n y = -∫ y, fderiv ℝ φ y e • kc n y := by
    intro n
    rw [← integral_add (hAint n) (hBint n), ← integral_congr_ae (hsplit n), hId n]
  have h1 : Tendsto (fun n => (∫ y, A n y) + ∫ y, B n y) atTop
      (𝓝 (0 + ∫ y, φ y • fderiv ℝ k y e)) := hlimA.add hlimB
  have h2 : Tendsto (fun n => (∫ y, A n y) + ∫ y, B n y) atTop
      (𝓝 (-∫ y, fderiv ℝ φ y e • k y)) := by
    simp_rw [hEq]; exact hlimL.neg
  have h3 := tendsto_nhds_unique h1 h2
  rw [zero_add] at h3
  rw [h3, neg_neg]

/-! ### The Riesz kernels -/

theorem one_le_d_of {a : ℝ} (ha : 0 ≤ a) (had : a + 1 < d) : 1 ≤ d := by
  have : (1 : ℝ) < d := by linarith
  exact_mod_cast this.le

theorem contDiffOn_rieszPotential (s : ℝ) : ContDiffOn ℝ 1 (rieszPotential (d := d) s) {0}ᶜ := by
  intro y hy
  have hy0 : y ≠ 0 := hy
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hs : s = 0
  · have h : rieszPotential (d := d) s = fun z => -Real.log ‖z‖ := by
      funext z; simp [rieszPotential, hs]
    rw [h]; exact ((contDiffAt_norm ℝ hy0).log hn).neg
  · have h : rieszPotential (d := d) s = fun z => ‖z‖ ^ (-s) / s := by
      funext z; simp [rieszPotential, hs]
    rw [h]; exact ((contDiffAt_norm ℝ hy0).rpow_const_of_ne hn).div_const s

theorem locallyIntegrable_rieszPotential {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) :
    LocallyIntegrable (rieszPotential (d := d) s) := by
  have hd : 1 ≤ d := one_le_d_of hs0 hsd
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := by
    rcases hs0.lt_or_eq with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · refine Or.inr ⟨h.symm, ?_⟩
      have : (1 : ℝ) < d := by rw [← h] at hsd; linarith
      have : 1 < d := by exact_mod_cast this
      omega
  obtain ⟨β, c, hβ, hc, hg⟩ := LaneD.FieldConv.abs_rieszPotential_le_kernel hs
  have hG : LocallyIntegrable (fun y : Pos d => c * (LaneA.nearOne β y + (1 + ‖y‖))) := by
    have h1 : LocallyIntegrable (fun y : Pos d => LaneA.nearOne β y + (1 + ‖y‖)) :=
      (LaneA.integrable_nearOne hd hβ).locallyIntegrable.add
        (continuous_const.add continuous_norm).locallyIntegrable
    intro x
    obtain ⟨U, hU, hi⟩ := h1 x
    exact ⟨U, hU, Integrable.const_mul hi c⟩
  refine hG.mono (LaneD.FieldConv.measurable_rieszPotential s).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hg y).trans (le_abs_self _)

theorem locallyIntegrable_fderiv_rieszPotential {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) :
    LocallyIntegrable (fderiv ℝ (rieszPotential (d := d) s)) := by
  have hd : 1 ≤ d := one_le_d_of hs0 hsd
  refine (LaneA.locallyIntegrable_rieszForce hd hs0 hsd).mono
    (measurable_fderiv ℝ _).aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero hd] with y hy
  rw [(LaneH.hasFDerivAt_rieszPotential s hy).fderiv, norm_neg, innerSL_apply_norm]

theorem exists_rieszPotential_near_bound {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) :
    ∃ a C : ℝ, 0 ≤ a ∧ a + 1 < d ∧
      ∀ y : Pos d, y ≠ 0 → ‖y‖ ≤ 1 → ‖rieszPotential s y‖ ≤ C * ‖y‖ ^ (-a) := by
  rcases hs0.lt_or_eq with hs | hs
  · refine ⟨s, s⁻¹, hs0, hsd, fun y _ _ => ?_⟩
    simp only [rieszPotential, hs.ne', ↓reduceIte, Real.norm_eq_abs]
    rw [abs_div, abs_of_pos hs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      div_eq_inv_mul]
  · subst hs
    have h2 : (2 : ℝ) ≤ d := by
      have : (1 : ℝ) < d := by linarith
      have : 1 < d := by exact_mod_cast this
      exact_mod_cast (show 2 ≤ d by omega)
    refine ⟨1 / 2, 2, by norm_num, by linarith, fun y hy h1 => ?_⟩
    have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
    simp only [rieszPotential, ↓reduceIte, Real.norm_eq_abs, abs_neg]
    have hlog : Real.log ‖y‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) h1
    rw [abs_of_nonpos hlog]
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr (-(1 / 2 : ℝ)))
    rw [Real.log_rpow hr] at h
    have : 0 < ‖y‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hr _
    linarith

/-- **`rieszFieldSmooth = K ⋆ ρ` on the whole space** (`0 ≤ s`, `s + 1 < d`), for a `C¹_c` spatial
density: `-∫ g_s(y) ∇ρ(x - y) dy = ∫ ρ(x - y) K_s(y) dy`. -/
theorem rieszFieldSmooth_eq_integral {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {f : Phase d → ℝ}
    (hρ : ContDiff ℝ 1 (spatialDensity f)) (hρc : HasCompactSupport (spatialDensity f))
    (x : Pos d) :
    rieszFieldSmooth s f x = ∫ y, spatialDensity f (x - y) • rieszForce s y := by
  have hd : 1 ≤ d := one_le_d_of hs0 hsd
  unfold rieszFieldSmooth
  set ρ := spatialDensity f with hρdef
  obtain ⟨a, C, ha, had, hkb⟩ := exists_rieszPotential_near_bound hs0 hsd
  set φ : Pos d → ℝ := fun y => ρ (x - y) with hφ
  have hφC : ContDiff ℝ 1 φ := hρ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := LaneH.hasCompactSupport_comp_sub hρc x
  have hρd : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
  have hφd : ∀ y, HasFDerivAt φ (-(fderiv ℝ ρ (x - y))) y := by
    intro y
    have := (hρd (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    simpa [hφ, Function.comp_def] using this
  have key := fun e => integral_fderiv_smul_sing (contDiffOn_rieszPotential s)
    (locallyIntegrable_rieszPotential hs0 hsd) (locallyIntegrable_fderiv_rieszPotential hs0 hsd)
    ha had hkb hφC hφc e
  have hgcs : HasCompactSupport (gradient ρ) :=
    (hρc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (Pos d)).symm) (map_zero _)
  have hgc : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.comp (hρ.continuous_fderiv one_ne_zero)
  have hLint : Integrable fun y => rieszPotential s y • gradient ρ (x - y) :=
    (locallyIntegrable_rieszPotential hs0 hsd).integrable_smul_right_of_hasCompactSupport
      (hgc.comp (continuous_const.sub continuous_id)) (LaneH.hasCompactSupport_comp_sub hgcs x)
  have hRint : Integrable fun y => ρ (x - y) • rieszForce s y :=
    (LaneA.locallyIntegrable_rieszForce hd hs0 hsd).integrable_smul_left_of_hasCompactSupport
      hφC.continuous hφc
  refine ext_inner_left ℝ fun v => ?_
  rw [inner_neg_right, ← integral_inner hLint, ← integral_inner hRint]
  have hL : ∀ y, inner ℝ v (rieszPotential s y • gradient ρ (x - y)) =
      -(fderiv ℝ φ y v • rieszPotential s y) := by
    intro y
    rw [(hφd y).fderiv, inner_smul_right, real_inner_comm, gradient,
      InnerProductSpace.toDual_symm_apply]
    simp only [neg_apply, smul_eq_mul]
    ring
  have hR : (fun y => inner ℝ v (ρ (x - y) • rieszForce s y)) =ᵐ[volume]
      fun y => -(φ y • fderiv ℝ (rieszPotential s) y v) := by
    filter_upwards [ae_ne_zero hd] with y hy
    rw [LaneH.fderiv_rieszPotential_apply s hy, inner_smul_right, real_inner_comm]
    simp [hφ, smul_eq_mul]
  simp_rw [hL]
  rw [integral_congr_ae hR, integral_neg, integral_neg, neg_neg, key v]

/-- Convolution form of `rieszFieldSmooth_eq_integral`. -/
theorem rieszFieldSmooth_eq_conv {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {f : Phase d → ℝ}
    (hρ : ContDiff ℝ 1 (spatialDensity f)) (hρc : HasCompactSupport (spatialDensity f)) :
    rieszFieldSmooth s f =
      rieszForce s ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] spatialDensity f := by
  funext x
  rw [rieszFieldSmooth_eq_integral hs0 hsd hρ hρc x, convolution_def]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]

/-! ### N6-F(ii): the field gradient for `s < d - 2` -/

theorem exists_norm_fderiv_rieszForce_le {s : ℝ} (hs0 : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Pos d, y ≠ 0 →
      ‖fderiv ℝ (rieszForce s) y‖ ≤ C * (LaneA.nearOne (s + 1) y + 1) := by
  obtain ⟨C, hC, hK⟩ := LaneH.exists_norm_iteratedFDeriv_rieszForce_le (d := d) s 1
  refine ⟨C, hC, fun y hy => ?_⟩
  have h1 := hK y hy
  rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  unfold LaneA.nearOne
  split_ifs with h
  · push_cast; linarith
  · push Not at h
    have : ‖y‖ ^ (-(s + 1 + ((1 : ℕ) : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h.le (by push_cast; linarith)
    linarith

/-- **N6-F(ii).** For `0 ≤ s` and `s + 2 < d` there is `C = C(d, s)` with
`‖D(rieszFieldSmooth s f)(x)‖ ≤ C (B + ‖ρ‖₁)` whenever `ρ = spatialDensity f ∈ C¹_c` and `|ρ| ≤ B`.
Proof: `F = K ⋆ ρ`, `D_e F(x) = ∫ (Dρ(x-y) e) K(y) dy = ∫ ρ(x-y) (DK(y) e) dy` (singular IBP, `a = s + 1`),
and `‖DK(y)‖ ≤ C₁ (|y|^{-(s+2)} 1_{|y| ≤ 1} + 1)`. -/
theorem exists_norm_fderiv_rieszFieldSmooth_le {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 2 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Phase d → ℝ, ContDiff ℝ 1 (spatialDensity f) →
      HasCompactSupport (spatialDensity f) → ∀ B : ℝ, (∀ y, |spatialDensity f y| ≤ B) →
        ∀ x, ‖fderiv ℝ (rieszFieldSmooth s f) x‖ ≤ C * (B + ∫ y, |spatialDensity f y|) := by
  have hsd1 : s + 1 < d := by linarith
  have hsd2 : s + 1 + 1 < d := by linarith
  have hd : 1 ≤ d := one_le_d_of hs0 hsd1
  obtain ⟨C1, hC1, hK1⟩ := exists_norm_fderiv_rieszForce_le (d := d) hs0
  set N1 := ∫ y, LaneA.nearOne (d := d) (s + 1) y with hN1
  have hN1i : Integrable (LaneA.nearOne (d := d) (s + 1)) := LaneA.integrable_nearOne hd hsd2
  have hN10 : 0 ≤ N1 := integral_nonneg (LaneA.nearOne_nonneg _)
  refine ⟨C1 * (N1 + 1), by positivity, fun f hρ hρc B hB x => ?_⟩
  set ρ := spatialDensity f with hρdef
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hKloc : LocallyIntegrable (rieszForce (d := d) s) :=
    LaneA.locallyIntegrable_rieszForce hd hs0 hsd1
  have hDKloc : LocallyIntegrable (fderiv ℝ (rieszForce (d := d) s)) := by
    have h1 : LocallyIntegrable (fun y : Pos d => LaneA.nearOne (s + 1) y + 1) :=
      hN1i.locallyIntegrable.add (locallyIntegrable_const 1)
    have hG : LocallyIntegrable (fun y : Pos d => C1 * (LaneA.nearOne (s + 1) y + 1)) := by
      intro z
      obtain ⟨U, hU, hi⟩ := h1 z
      exact ⟨U, hU, Integrable.const_mul hi C1⟩
    refine hG.mono (measurable_fderiv ℝ _).aestronglyMeasurable ?_
    filter_upwards [ae_ne_zero hd] with y hy
    have := LaneA.nearOne_nonneg (d := d) (s + 1) y
    rw [Real.norm_of_nonneg (by positivity)]
    exact hK1 y hy
  have hkb : ∀ y : Pos d, y ≠ 0 → ‖y‖ ≤ 1 → ‖rieszForce s y‖ ≤ 1 * ‖y‖ ^ (-(s + 1)) :=
    fun y _ _ => by rw [one_mul]; exact LaneA.norm_rieszForce_le_rpow s y
  set φ : Pos d → ℝ := fun y => ρ (x - y) with hφ
  have hφC : ContDiff ℝ 1 φ := hρ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := LaneH.hasCompactSupport_comp_sub hρc x
  have hρd : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
  have hφd : ∀ y, HasFDerivAt φ (-(fderiv ℝ ρ (x - y))) y := by
    intro y
    have := (hρd (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    simpa [hφ, Function.comp_def] using this
  have key := fun e => integral_fderiv_smul_sing
    ((LaneH.contDiffOn_rieszForce (d := d) s).of_le (by exact_mod_cast le_top)) hKloc hDKloc
    (by linarith : (0 : ℝ) ≤ s + 1) hsd2 hkb hφC hφc e
  rw [rieszFieldSmooth_eq_conv hs0 hsd1 hρ hρc,
    (hρc.hasFDerivAt_convolution_right _ hKloc hρ x).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  have hex := (hρc.fderiv ℝ).convolutionExists_right
    (((ContinuousLinearMap.lsmul ℝ ℝ).flip : Pos d →L[ℝ] ℝ →L[ℝ] Pos d).precompR (Pos d))
    hKloc (hρ.continuous_fderiv one_ne_zero) x
  rw [convolution_def, ContinuousLinearMap.integral_apply hex e]
  have happ : ∀ t, (((ContinuousLinearMap.lsmul ℝ ℝ).flip : Pos d →L[ℝ] ℝ →L[ℝ] Pos d).precompR
      (Pos d) (rieszForce s t) (fderiv ℝ ρ (x - t))) e = fderiv ℝ ρ (x - t) e • rieszForce s t :=
    fun t => by simp
  simp_rw [happ]
  have hcongr : (fun t => fderiv ℝ ρ (x - t) e • rieszForce s t) =
      fun t => -(fderiv ℝ φ t e • rieszForce s t) := by
    funext t; rw [(hφd t).fderiv]; simp
  rw [hcongr, integral_neg, key e, neg_neg]
  -- the bound
  have hρabs : Integrable fun t => |ρ (x - t)| :=
    hφC.continuous.abs.integrable_of_hasCompactSupport hφc.abs
  set g : Pos d → ℝ := fun t => ‖e‖ * C1 * (B * LaneA.nearOne (s + 1) t + |ρ (x - t)|) with hg
  have hgi : Integrable g := ((hN1i.const_mul B).add hρabs).const_mul (‖e‖ * C1)
  have hle : ∀ᵐ t, ‖φ t • fderiv ℝ (rieszForce s) t e‖ ≤ g t := by
    filter_upwards [ae_ne_zero hd] with t ht
    have hn := LaneA.nearOne_nonneg (d := d) (s + 1) t
    rw [norm_smul, Real.norm_eq_abs]
    calc |φ t| * ‖fderiv ℝ (rieszForce s) t e‖
        ≤ |φ t| * (C1 * (LaneA.nearOne (s + 1) t + 1) * ‖e‖) :=
          mul_le_mul_of_nonneg_left (((fderiv ℝ (rieszForce s) t).le_opNorm e).trans
            (mul_le_mul_of_nonneg_right (hK1 t ht) (norm_nonneg e))) (abs_nonneg _)
      _ = ‖e‖ * C1 * (|ρ (x - t)| * LaneA.nearOne (s + 1) t + |ρ (x - t)|) := by
          simp only [hφ]; ring
      _ ≤ g t := by
          simp only [hg]
          exact mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right (hB _) hn) le_rfl) (by positivity)
  refine (norm_integral_le_of_norm_le hgi hle).trans ?_
  have hI : ∫ t, |ρ (x - t)| = ∫ t, |ρ t| := integral_sub_left_eq_self (fun t => |ρ t|) volume x
  have hgint : ∫ t, g t = ‖e‖ * C1 * (B * N1 + ∫ t, |ρ t|) := by
    simp only [hg]
    rw [integral_const_mul, integral_add (hN1i.const_mul B) hρabs, integral_const_mul, hI]
  rw [hgint]
  have hI0 : 0 ≤ ∫ t, |ρ t| := integral_nonneg fun t => abs_nonneg _
  have h3 : B * N1 + ∫ t, |ρ t| ≤ (N1 + 1) * (B + ∫ t, |ρ t|) := by
    nlinarith [mul_nonneg hN10 hI0]
  calc ‖e‖ * C1 * (B * N1 + ∫ t, |ρ t|) ≤ ‖e‖ * C1 * ((N1 + 1) * (B + ∫ t, |ρ t|)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C1 * (N1 + 1) * (B + ∫ y, |ρ y|) * ‖e‖ := by ring

end KineticRiesz.Impl.LaneE.SingIBP
