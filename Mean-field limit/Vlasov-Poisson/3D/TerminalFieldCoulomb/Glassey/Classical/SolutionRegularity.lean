import Mathlib
import TerminalFieldCoulomb.Frozen.CoulombField
import TerminalFieldCoulomb.Glassey.Classical.Characteristics
import TerminalFieldCoulomb.Glassey.Classical.Kernel

/-!
# Elementary regularity of a `C¹` phase-space density with bounded support

For `u : ℝ → Phase → ℝ` that is `C¹` on `[0, ∞) × ℝ⁶` (frozen form) and whose support on the
horizon `[0, T]` lies in `{‖x‖ ≤ R, ‖v‖ ≤ R}` (frozen `HasLocallyBoundedSupport` shape):

* `u` is bounded and Lipschitz in `z`, uniformly for `t ∈ [0, T]`, and uniformly continuous in
  `t` (uniformly in `z`);
* the density `ρ = spatialDensity u` is bounded, supported in `‖y‖ ≤ R`, Lipschitz;
* the field `coulombField u t` is integrable-defined, Lipschitz in `x` uniformly on `[0, T]`, and
  continuous in `t`;
* the time-clamped field `clampField c u T` is an `IsLipSpaceField`, so its characteristics exist
  globally.

Used by the uniqueness proof (supporting estimate `g_uniqueness`); no analytic estimate of
Glassey §4.2.3–4.2.6 is used.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal

/-- `|B(0, R)|`, closed ball, in `ℝ³`. -/
noncomputable def cBallVol (R : ℝ) : ℝ := volume.real (closedBall (0 : Space) R)

theorem cBallVol_nonneg (R : ℝ) : 0 ≤ cBallVol R := measureReal_nonneg

/-- Integral bound for a function supported in a closed ball. -/
theorem abs_integral_le_of_support {g : Space → ℝ} {η R : ℝ} (hη : ∀ v, |g v| ≤ η)
    (hsupp : ∀ v, g v ≠ 0 → ‖v‖ ≤ R) : |∫ v, g v| ≤ η * cBallVol R := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : Space) R)
    (fun v hv => by
      by_contra h
      exact hv (mem_closedBall_zero_iff.2 (hsupp v h)))]
  rw [← Real.norm_eq_abs]
  exact MeasureTheory.norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    (fun v _ => (Real.norm_eq_abs _).symm ▸ hη v)

section Solution

variable {u : ℝ → Phase → ℝ} {T R : ℝ}

/-- Standing hypotheses on a density: `C¹` on `[0,∞) × ℝ⁶` and support in `‖x‖, ‖v‖ ≤ R` on
`[0, T]`. -/
structure IsC1Bounded (u : ℝ → Phase → ℝ) (T R : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => u p.1 p.2) (Ici 0 ×ˢ univ)
  support : ∀ t ∈ Icc 0 T, ∀ x v, u t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R

namespace IsC1Bounded

variable (h : IsC1Bounded u T R)
include h

theorem norm_le_of_ne_zero {t : ℝ} (ht : t ∈ Icc 0 T) {z : Phase} (hz : u t z ≠ 0) :
    ‖z‖ ≤ 2 * R := by
  have := h.support t ht z.pos z.vel hz
  calc ‖z‖ = ‖phase z.pos z.vel‖ := rfl
    _ ≤ ‖z.pos‖ + ‖z.vel‖ := norm_phase_le _ _
    _ ≤ 2 * R := by linarith [this.1, this.2]

theorem eq_zero_of_norm_gt {t : ℝ} (ht : t ∈ Icc 0 T) {z : Phase} (hz : 2 * R < ‖z‖) :
    u t z = 0 := by
  by_contra hne; exact absurd (h.norm_le_of_ne_zero ht hne) (not_le.2 hz)

theorem continuous_slice {t : ℝ} (ht : 0 ≤ t) : Continuous (u t) :=
  h.contDiffOn.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht, trivial⟩)

theorem exists_bound : ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ z, |u t z| ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : Phase) (2 * R))).exists_bound_of_continuousOn
    (h.contDiffOn.continuousOn.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
  refine ⟨max M 0, le_max_right _ _, fun t ht z => ?_⟩
  by_cases hz : u t z = 0
  · simp [hz]
  have := hM (t, z) ⟨ht, mem_closedBall_zero_iff.2 (h.norm_le_of_ne_zero ht hz)⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem exists_lipschitz :
    ∃ Λ, 0 ≤ Λ ∧ ∀ t ∈ Icc 0 T, ∀ z z', |u t z - u t z'| ≤ Λ * ‖z - z'‖ := by
  set U : ℝ × Phase → ℝ := fun p => u p.1 p.2
  set S : Set (ℝ × Phase) := Ici 0 ×ˢ univ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hDc : ContinuousOn (fun p => fderivWithin ℝ U S p) S :=
    h.contDiffOn.continuousOn_fderivWithin hS le_rfl
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : Phase) (2 * R + 1))).exists_bound_of_continuousOn
    (hDc.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
  refine ⟨max B 0, le_max_right _ _, fun t ht z z' => ?_⟩
  have hd : ∀ y, HasFDerivAt (u t)
      ((fderivWithin ℝ U S (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ Phase)) y := by
    intro y
    have hU : HasFDerivWithinAt U (fderivWithin ℝ U S (t, y)) S (t, y) :=
      ((h.contDiffOn.differentiableOn one_ne_zero) (t, y) ⟨ht.1, trivial⟩).hasFDerivWithinAt
    have hg : HasFDerivWithinAt (fun y' : Phase => (t, y')) (ContinuousLinearMap.inr ℝ ℝ Phase)
        univ y := (hasFDerivAt_prodMk_right t y).hasFDerivWithinAt
    have := hU.comp y hg (fun y' _ => ⟨ht.1, trivial⟩)
    exact hasFDerivWithinAt_univ.1 this
  have hd0 : ∀ y ∉ closedBall (0 : Phase) (2 * R + 1), HasFDerivAt (u t) (0 : Phase →L[ℝ] ℝ) y := by
    intro y hy
    rw [mem_closedBall_zero_iff, not_le] at hy
    have hev : u t =ᶠ[𝓝 y] fun _ => 0 := by
      have hopen : IsOpen {y : Phase | 2 * R < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show 2 * R < ‖y‖ by linarith)] with y' hy'
      exact h.eq_zero_of_norm_gt ht hy'
    exact (hasFDerivAt_const 0 y).congr_of_eventuallyEq hev
  classical
  set f' : Phase → Phase →L[ℝ] ℝ := fun y => if y ∈ closedBall (0 : Phase) (2 * R + 1) then
    (fderivWithin ℝ U S (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) else 0 with hf'
  have hf'd : ∀ y ∈ (univ : Set Phase), HasFDerivWithinAt (u t) (f' y) univ y := by
    intro y _
    rw [hf']; dsimp only
    split_ifs with hy
    · exact (hd y).hasFDerivWithinAt
    · exact (hd0 y hy).hasFDerivWithinAt
  have hbound : ∀ y ∈ (univ : Set Phase), ‖f' y‖ ≤ max B 0 := by
    intro y _
    rw [hf']; dsimp only
    split_ifs with hy
    · calc ‖(fderivWithin ℝ U S (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ Phase)‖
          ≤ ‖fderivWithin ℝ U S (t, y)‖ * ‖ContinuousLinearMap.inr ℝ ℝ Phase‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ max B 0 * 1 := by
            gcongr
            · exact (hB (t, y) ⟨ht, hy⟩).trans (le_max_left _ _)
            · exact ContinuousLinearMap.norm_inr_le_one ℝ ℝ Phase
        _ = max B 0 := mul_one _
    · simp
  have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hf'd hbound (mem_univ z')
    (mem_univ z)
  rwa [Real.norm_eq_abs] at this

theorem uniform_time :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, |t - t'| < δ → ∀ z, |u t z - u t' z| < ε := by
  intro ε hε
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : Phase) (2 * R))
  have hUC := hK.uniformContinuousOn_of_continuous
    (h.contDiffOn.continuousOn.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hUC ε hε
  refine ⟨δ, hδ, fun t ht t' ht' htt' z => ?_⟩
  by_cases hz : ‖z‖ ≤ 2 * R
  · have hz' : z ∈ closedBall (0 : Phase) (2 * R) := mem_closedBall_zero_iff.2 hz
    have := hδ' (t, z) ⟨ht, hz'⟩ (t', z) ⟨ht', hz'⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq]; simpa using htt')
    rwa [Real.dist_eq] at this
  · push Not at hz
    rw [h.eq_zero_of_norm_gt ht hz, h.eq_zero_of_norm_gt ht' hz, sub_zero, abs_zero]
    exact hε

/-! ### The density -/

theorem integrable_slice {t : ℝ} (ht : t ∈ Icc 0 T) (y : Space) :
    Integrable fun v => u t (phase y v) := by
  have hc : Continuous fun v => u t (phase y v) :=
    (h.continuous_slice ht.1).comp (phaseL.continuous.comp (continuous_const.prodMk continuous_id))
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) fun v hv => ?_)
  by_contra hne
  exact hv (mem_closedBall_zero_iff.2 (h.support t ht y v hne).2)

theorem density_support {t : ℝ} (ht : t ∈ Icc 0 T) {y : Space} (hy : spatialDensity u t y ≠ 0) :
    ‖y‖ ≤ R := by
  by_contra hlt
  apply hy
  unfold spatialDensity
  have : (fun v => u t (phase y v)) = fun _ => 0 := by
    funext v
    by_contra hne
    exact hlt (h.support t ht y v hne).1
  rw [this, integral_zero]

theorem density_bound {M : ℝ} (hM : ∀ t ∈ Icc 0 T, ∀ z, |u t z| ≤ M) {t : ℝ}
    (ht : t ∈ Icc 0 T) (y : Space) : |spatialDensity u t y| ≤ M * cBallVol R :=
  abs_integral_le_of_support (fun _ => hM t ht _) (fun v hv => (h.support t ht y v hv).2)

theorem density_lipschitz {Λ : ℝ} (hΛ : ∀ t ∈ Icc 0 T, ∀ z z', |u t z - u t z'| ≤ Λ * ‖z - z'‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) (y y' : Space) :
    |spatialDensity u t y - spatialDensity u t y'| ≤ Λ * cBallVol R * ‖y - y'‖ := by
  unfold spatialDensity
  rw [← integral_sub (h.integrable_slice ht y) (h.integrable_slice ht y')]
  have := abs_integral_le_of_support (g := fun v => u t (phase y v) - u t (phase y' v))
    (η := Λ * ‖y - y'‖) (R := R) (fun v => by
      have := hΛ t ht (phase y v) (phase y' v)
      rwa [phase_sub, sub_self, norm_phase_zero] at this)
    (fun v hv => by
      by_contra hlt
      apply hv
      have h1 : u t (phase y v) = 0 := by
        by_contra hne; exact hlt (h.support t ht y v hne).2
      have h2 : u t (phase y' v) = 0 := by
        by_contra hne; exact hlt (h.support t ht y' v hne).2
      rw [h1, h2, sub_zero])
  calc _ ≤ Λ * ‖y - y'‖ * cBallVol R := this
    _ = Λ * cBallVol R * ‖y - y'‖ := by ring

theorem continuous_density {t : ℝ} (ht : t ∈ Icc 0 T) : Continuous (spatialDensity u t) := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := h.exists_lipschitz
  have hL : LipschitzWith (Real.toNNReal (Λ * cBallVol R)) (spatialDensity u t) :=
    LipschitzWith.of_dist_le_mul fun y y' => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hΛ0 (cBallVol_nonneg R))]
      exact h.density_lipschitz hΛ ht y y'
  exact hL.continuous

/-! ### The field -/

theorem field_integrable {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space) :
    Integrable fun y => spatialDensity u t y • coulombForce (x - y) := by
  obtain ⟨M, -, hM⟩ := h.exists_bound
  exact (field_bound (h.continuous_density ht).aestronglyMeasurable (M := M * cBallVol R)
    (R := R + 1) (h.density_bound hM ht)
    (fun y hy => by linarith [h.density_support ht hy]) x).1

theorem exists_field_lipschitz : ∃ L, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ x x',
    ‖coulombField u t x - coulombField u t x'‖ ≤ L * ‖x - x'‖ := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  obtain ⟨Λ, hΛ0, hΛ⟩ := h.exists_lipschitz
  refine ⟨2 * (Λ * cBallVol R) * kernelConst (R + 1), by
    have := cBallVol_nonneg R; have := kernelConst_nonneg (R + 1); positivity,
    fun t ht x x' => ?_⟩
  exact field_lipschitz (h.continuous_density ht).aestronglyMeasurable
    (h.density_bound hM ht) (fun y hy => by linarith [h.density_support ht hy])
    (mul_nonneg hΛ0 (cBallVol_nonneg R)) (h.density_lipschitz hΛ ht) x x'

end IsC1Bounded

/-- Difference of the fields of two bounded `C¹` densities (possibly at different times). -/
theorem field_diff_le {u₁ u₂ : ℝ → Phase → ℝ} {T R : ℝ} (h₁ : IsC1Bounded u₁ T R)
    (h₂ : IsC1Bounded u₂ T R) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) {η : ℝ}
    (hη : ∀ z, |u₁ t₁ z - u₂ t₂ z| ≤ η) (x : Space) :
    ‖coulombField u₁ t₁ x - coulombField u₂ t₂ x‖ ≤ η * cBallVol R * kernelConst (R + 1) := by
  unfold coulombField
  rw [field_sub (h₁.field_integrable ht₁ x) (h₂.field_integrable ht₂ x)]
  have hρ : ∀ y, |spatialDensity u₁ t₁ y - spatialDensity u₂ t₂ y| ≤ η * cBallVol R := by
    intro y
    unfold spatialDensity
    rw [← integral_sub (h₁.integrable_slice ht₁ y) (h₂.integrable_slice ht₂ y)]
    refine abs_integral_le_of_support (fun v => hη _) (fun v hv => ?_)
    by_contra hlt
    apply hv
    have e1 : u₁ t₁ (phase y v) = 0 := by
      by_contra hne; exact hlt (h₁.support t₁ ht₁ y v hne).2
    have e2 : u₂ t₂ (phase y v) = 0 := by
      by_contra hne; exact hlt (h₂.support t₂ ht₂ y v hne).2
    rw [e1, e2, sub_zero]
  exact (field_bound
    ((h₁.continuous_density ht₁).sub (h₂.continuous_density ht₂)).aestronglyMeasurable
    hρ (fun y hy => by
      by_contra hlt
      apply hy
      have e1 : spatialDensity u₁ t₁ y = 0 := by
        by_contra hne; linarith [h₁.density_support ht₁ hne]
      have e2 : spatialDensity u₂ t₂ y = 0 := by
        by_contra hne; linarith [h₂.density_support ht₂ hne]
      show spatialDensity u₁ t₁ y - spatialDensity u₂ t₂ y = 0
      rw [e1, e2, sub_zero]) x).2

/-- The time-clamped, rescaled field `c • (K * ρ)(max 0 (min T s), x)`. -/
noncomputable def clampField (c : ℝ) (u : ℝ → Phase → ℝ) (T : ℝ) : ℝ → Space → Space :=
  fun s x => c • coulombField u (max 0 (min T s)) x

theorem clamp_mem {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : max 0 (min T s) ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

theorem clamp_of_mem {T s : ℝ} (hs : s ∈ Icc 0 T) : max 0 (min T s) = s := by
  rw [min_eq_right hs.2, max_eq_right hs.1]

theorem clampField_of_mem {c : ℝ} {u : ℝ → Phase → ℝ} {T s : ℝ} (hs : s ∈ Icc 0 T) (x : Space) :
    clampField c u T s x = c • coulombField u s x := by
  simp only [clampField, clamp_of_mem hs]

theorem IsC1Bounded.continuousOn_field (h : IsC1Bounded u T R) (x : Space) :
    ContinuousOn (fun t => coulombField u t x) (Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  set C := cBallVol R * kernelConst (R + 1) with hC
  have hC0 : 0 ≤ C := mul_nonneg (cBallVol_nonneg R) (kernelConst_nonneg _)
  obtain ⟨δ, hδ, hδ'⟩ := h.uniform_time (ε / (2 * (C + 1))) (by positivity)
  refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
  rw [dist_eq_norm]
  have := field_diff_le h h ht' ht (η := ε / (2 * (C + 1)))
    (fun z => (hδ' t' ht' t ht (by rwa [← Real.dist_eq]) z).le) x
  calc _ ≤ ε / (2 * (C + 1)) * cBallVol R * kernelConst (R + 1) := this
    _ = ε / (2 * (C + 1)) * C := by rw [hC]; ring
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

theorem IsC1Bounded.isLipSpaceField_clampField (h : IsC1Bounded u T R) (hT : 0 ≤ T) (c : ℝ) :
    IsLipSpaceField (clampField c u T) := by
  obtain ⟨L, hL0, hL⟩ := h.exists_field_lipschitz
  have hlip : ∀ s, LipschitzWith (‖c‖₊ * Real.toNNReal L) (clampField c u T s) := by
    intro s
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [dist_eq_norm, dist_eq_norm]
    simp only [clampField, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnnorm,
      Real.coe_toNNReal _ hL0]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL _ (clamp_mem hT s) x x') (norm_nonneg c)
  refine ⟨?_, fun _ => ⟨_, fun t _ => hlip t⟩⟩
  refine continuous_prod_of_continuous_lipschitzWith' _ _ (fun s => hlip s) fun x => ?_
  have hcl : Continuous fun s : ℝ => max 0 (min T s) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact ((h.continuousOn_field x).comp_continuous hcl (clamp_mem hT)).const_smul c

end Solution

end TerminalFieldCoulomb.Glassey
