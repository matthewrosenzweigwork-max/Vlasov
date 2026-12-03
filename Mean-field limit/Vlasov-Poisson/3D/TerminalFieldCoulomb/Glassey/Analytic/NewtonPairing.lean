import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.Integrability
import TerminalFieldCoulomb.Potential.FieldSupBound
import TerminalFieldCoulomb.Potential.Divergence
import TerminalFieldCoulomb.Glassey.Analytic.FieldDerivative
import TerminalFieldCoulomb.Glassey.Analytic.KernelCutoff
import TerminalFieldCoulomb.Glassey.Analytic.PotentialDecay

/-!
# Newton's identity `∫ ⟨K*σ, K*ρ⟩ = 4π ∫ ρ · (σ * ‖·‖⁻¹)` (supporting estimate `g_energy`, (4.14))

Proof (in place of the source's formal integration by parts, which needs decay at infinity):
1. `weak_div`: `div (K*ρ) = 4πρ` in the weak sense, `∫ dφ_x(K*ρ(x)) dx = -4π ∫ ρ φ` for `φ ∈ C¹_c`
   (Fubini + `divergence_coulombForce` translated);
2. test with `φ_R = (1 - θ_R) · potOf σ` where `θ_R = cutoff R`, use `∇ potOf σ = -(K*σ)`, the decay
   `|potOf σ| ≲ 1/|x|`, `|K*ρ| ≲ 1/|x|²`, and let `R → ∞`.
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Convolution

open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

theorem coulombForce_norm_le_nearKernel_add_one (z : Space) :
    ‖coulombForce z‖ ≤ nearKernel z + 1 := by
  rw [norm_coulombForce]
  by_cases h1 : ‖z‖ < 1
  · have : nearKernel z = (‖z‖ ^ 2)⁻¹ := by simp [nearKernel, Set.indicator, h1]
    rw [this]; linarith
  · have hle : (‖z‖ ^ 2)⁻¹ ≤ 1 := by
      have h1' : 1 ≤ ‖z‖ := not_lt.mp h1
      have : 1 ≤ ‖z‖ ^ 2 := by nlinarith
      exact inv_le_one_of_one_le₀ this
    have := nearKernel_nonneg z
    linarith

section WeakDiv

variable {ρ φ : Space → ℝ}

/-- **Weak divergence of the Coulomb field**: for `ρ` continuous with compact support and
`φ ∈ C¹_c`, `∫ dφ_x(K*ρ(x)) dx = -4π ∫ ρ φ`. -/
theorem weak_div (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ φ x (fieldOf ρ x) = -(4 * Real.pi) * ∫ y, ρ y * φ y := by
  have hdφ : Continuous (fun x => fderiv ℝ φ x) := hφ.continuous_fderiv one_ne_zero
  have hdc : HasCompactSupport (fun x => fderiv ℝ φ x) := hφc.fderiv (𝕜 := ℝ)
  set F : Space × Space → ℝ := fun p => ρ p.2 * fderiv ℝ φ p.1 (coulombForce (p.1 - p.2)) with hF
  -- integrability on the product
  have hFint : Integrable F (volume.prod volume) := by
    obtain ⟨A, hA⟩ := hdφ.norm.bounded_above_of_compact_support hdc.norm
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    have hρi : Integrable ρ := integrable_of_cc hρ hρc
    have hb1 : Integrable (fun p : Space × Space => |ρ p.2| * nearKernel (p.1 - p.2))
        (volume.prod volume) := by
      have := Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hρi.abs
        integrable_nearKernel (μ := (volume : Measure Space))
      simpa only [ContinuousLinearMap.mul_apply'] using this
    have hb2 : Integrable (fun p : Space × Space => ‖fderiv ℝ φ p.1‖ * |ρ p.2|) (volume.prod volume) :=
      Integrable.mul_prod (hdφ.norm.integrable_of_hasCompactSupport hdc.norm) hρi.abs
    have hmeas : Measurable F := by
      have h1 : Measurable (fun p : Space × Space => fderiv ℝ φ p.1 (coulombForce (p.1 - p.2))) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Space) (F := ℝ)).continuous.measurable.comp
          ((hdφ.measurable.comp measurable_fst).prodMk
            (measurable_coulombForce.comp (measurable_fst.sub measurable_snd)))
      exact (hρ.measurable.comp measurable_snd).mul h1
    refine ((hb1.const_mul A).add hb2).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => ?_))
    have hFp : ‖F p‖ = |ρ p.2| * ‖fderiv ℝ φ p.1 (coulombForce (p.1 - p.2))‖ := by
      simp [hF, norm_mul]
    rw [hFp]
    have hK := coulombForce_norm_le_nearKernel_add_one (p.1 - p.2)
    have h1 : ‖fderiv ℝ φ p.1 (coulombForce (p.1 - p.2))‖ ≤ ‖fderiv ℝ φ p.1‖ * ‖coulombForce (p.1 - p.2)‖ :=
      (fderiv ℝ φ p.1).le_opNorm _
    have hA' : ‖fderiv ℝ φ p.1‖ ≤ A := by simpa using hA p.1
    have hnk := nearKernel_nonneg (p.1 - p.2)
    have h2 : ‖fderiv ℝ φ p.1‖ * ‖coulombForce (p.1 - p.2)‖ ≤
        A * nearKernel (p.1 - p.2) + ‖fderiv ℝ φ p.1‖ := by
      have := mul_le_mul_of_nonneg_left hK (norm_nonneg (fderiv ℝ φ p.1))
      nlinarith [mul_le_mul_of_nonneg_right hA' hnk]
    have h3 : |ρ p.2| * ‖fderiv ℝ φ p.1 (coulombForce (p.1 - p.2))‖ ≤
        |ρ p.2| * (A * nearKernel (p.1 - p.2) + ‖fderiv ℝ φ p.1‖) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
    show _ ≤ A * (|ρ p.2| * nearKernel (p.1 - p.2)) + ‖fderiv ℝ φ p.1‖ * |ρ p.2|
    nlinarith [h3]
  -- left side as an iterated integral
  have e1 : ∀ x, fderiv ℝ φ x (fieldOf ρ x) = ∫ y, ρ y * fderiv ℝ φ x (coulombForce (x - y)) := by
    intro x
    unfold fieldOf
    rw [← (fderiv ℝ φ x).integral_comp_comm (integrable_field_integrand hρ hρc x)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    simp [map_smul]
  have step : ∫ x, fderiv ℝ φ x (fieldOf ρ x) = ∫ y, ∫ x, ρ y * fderiv ℝ φ x (coulombForce (x - y)) := by
    simp_rw [e1]
    exact integral_integral_swap (f := fun x y => ρ y * fderiv ℝ φ x (coulombForce (x - y))) hFint
  rw [step]
  have e2 : ∀ y, ∫ x, ρ y * fderiv ℝ φ x (coulombForce (x - y)) = ρ y * (-(4 * Real.pi) * φ y) := by
    intro y
    rw [integral_const_mul]
    congr 1
    have hφy : ContDiff ℝ 1 (fun x => φ (x + y)) := hφ.comp (contDiff_id.add contDiff_const)
    have hcy : HasCompactSupport (fun x => φ (x + y)) :=
      hφc.comp_isClosedEmbedding (Homeomorph.addRight y).isClosedEmbedding
    have := (divergence_coulombForce hφy hcy).2
    have e3 : ∀ x, fderiv ℝ (fun x => φ (x + y)) x = fderiv ℝ φ (x + y) := fun x =>
      fderiv_comp_add_right y
    simp only [e3, zero_add] at this
    rw [← integral_add_right_eq_self (fun x => fderiv ℝ φ x (coulombForce (x - y))) y]
    simpa using this
  simp_rw [e2]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  ring

end WeakDiv

section Pairing

theorem exists_support_radius {f : Space → ℝ} (hc : HasCompactSupport f) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ y, f y ≠ 0 → ‖y‖ ≤ R0 := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Space)
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun y hy => ?_⟩
  have := hR (subset_tsupport _ hy)
  rw [mem_closedBall_zero_iff] at this
  exact this.trans (le_max_left _ _)

theorem integrable_inner_fields {G H : Space → Space} (hG : Continuous G) (hH : Continuous H)
    {B B' A A' r0 : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hr0 : 0 < r0) (hGB : ∀ x, ‖G x‖ ≤ B) (hHB : ∀ x, ‖H x‖ ≤ B')
    (hGf : ∀ x, r0 < ‖x‖ → ‖G x‖ ≤ A / ‖x‖ ^ 2) (hHf : ∀ x, r0 < ‖x‖ → ‖H x‖ ≤ A' / ‖x‖ ^ 2) :
    Integrable (fun x => ⟪G x, H x⟫) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hGB 0)
  have hB' : 0 ≤ B' := (norm_nonneg _).trans (hHB 0)
  have hAA : 0 ≤ A * A' := mul_nonneg hA hA'
  have hball : Integrable ((closedBall (0 : Space) r0).indicator (fun _ => B * B')) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hfar : Integrable (fun x => A * A' * farInv4 r0 x) := (integrable_farInv4 hr0).const_mul _
  refine (hball.add hfar).mono' ((hG.inner hH).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun x => ?_))
  by_cases hx : ‖x‖ ≤ r0
  · rw [Pi.add_apply, Set.indicator_of_mem (show x ∈ closedBall (0 : Space) r0 by simpa using hx)]
    have : farInv4 r0 x = 0 := by
      unfold farInv4; rw [Set.indicator_of_notMem (by simpa using hx)]
    rw [this, mul_zero, add_zero]
    calc ‖⟪G x, H x⟫‖ ≤ ‖G x‖ * ‖H x‖ := norm_inner_le_norm _ _
      _ ≤ B * B' := mul_le_mul (hGB x) (hHB x) (norm_nonneg _) hB
  · have hx' : r0 < ‖x‖ := not_le.mp hx
    rw [Pi.add_apply, Set.indicator_of_notMem (show x ∉ closedBall (0 : Space) r0 by simpa using hx),
      zero_add]
    have : farInv4 r0 x = (‖x‖ ^ 4)⁻¹ := by
      unfold farInv4; rw [Set.indicator_of_mem (show ‖x‖ ∈ Ioi r0 from hx')]
    rw [this]
    have hxp : 0 < ‖x‖ := lt_trans hr0 hx'
    calc ‖⟪G x, H x⟫‖ ≤ ‖G x‖ * ‖H x‖ := norm_inner_le_norm _ _
      _ ≤ (A / ‖x‖ ^ 2) * (A' / ‖x‖ ^ 2) :=
          mul_le_mul (hGf x hx') (hHf x hx') (norm_nonneg _)
            ((norm_nonneg _).trans (hGf x hx'))
      _ = A * A' * (‖x‖ ^ 4)⁻¹ := by field_simp

end Pairing

section Newton

theorem integrable_field_pair {ρ σ : Space → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hσ : Continuous σ) (hσc : HasCompactSupport σ) (hGρ : Continuous (fieldOf ρ))
    (hGσ : Continuous (fieldOf σ)) :
    Integrable (fun x => ⟪fieldOf σ x, fieldOf ρ x⟫) := by
  obtain ⟨Rρ, hRρ, hsρ⟩ := exists_support_radius hρc
  obtain ⟨Rσ, hRσ, hsσ⟩ := exists_support_radius hσc
  obtain ⟨Bρ, hBρ⟩ := exists_field_bound hρ hρc
  obtain ⟨Bσ, hBσ⟩ := exists_field_bound hσ hσc
  have hm1 : 0 ≤ ∫ y, |ρ y| := integral_nonneg (fun y => abs_nonneg _)
  have hm2 : 0 ≤ ∫ y, |σ y| := integral_nonneg (fun y => abs_nonneg _)
  refine integrable_inner_fields hGσ hGρ (A := 4 * ∫ y, |σ y|) (A' := 4 * ∫ y, |ρ y|)
    (r0 := 2 * max Rρ Rσ) (by positivity) (by positivity)
    (by have := le_max_left Rρ Rσ; have := le_max_right Rρ Rσ; linarith [lt_of_lt_of_le hRρ (le_max_left Rρ Rσ)])
    hBσ hBρ (fun x hx => ?_) (fun x hx => ?_)
  · exact norm_fieldOf_le_far hσ hσc hRσ hsσ (by
      have := le_max_right Rρ Rσ; linarith)
  · exact norm_fieldOf_le_far hρ hρc hRρ hsρ (by
      have := le_max_left Rρ Rσ; linarith)

/-- **Newton's identity.**  For `ρ` continuous, `σ ∈ C¹` (both with compact support) and continuous
fields: `∫ ⟨K*σ, K*ρ⟩ = 4π ∫ ρ · potOf σ`. -/
theorem newton_pairing {ρ σ : Space → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hσ : ContDiff ℝ 1 σ) (hσc : HasCompactSupport σ) (hGρ : Continuous (fieldOf ρ))
    (hGσ : Continuous (fieldOf σ)) :
    ∫ x, ⟪fieldOf σ x, fieldOf ρ x⟫ = 4 * Real.pi * ∫ y, ρ y * potOf σ y := by
  have hint := integrable_field_pair hρ hρc hσ.continuous hσc hGρ hGσ
  obtain ⟨Rρ, hRρ, hsρ⟩ := exists_support_radius hρc
  obtain ⟨Rσ, hRσ, hsσ⟩ := exists_support_radius hσc
  obtain ⟨Bρ, hBρ⟩ := exists_field_bound hρ hρc
  set mρ : ℝ := ∫ y, |ρ y| with hmρ
  set mσ : ℝ := ∫ y, |σ y| with hmσ
  have hmρ0 : 0 ≤ mρ := integral_nonneg (fun y => abs_nonneg _)
  have hmσ0 : 0 ≤ mσ := integral_nonneg (fun y => abs_nonneg _)
  set r0 : ℝ := 2 * max Rρ Rσ with hr0
  have hr0pos : 0 < r0 := by
    have := lt_of_lt_of_le hRρ (le_max_left Rρ Rσ); rw [hr0]; linarith
  have hdu : ∀ x, HasFDerivAt (potOf σ) (-(innerSL ℝ (fieldOf σ x))) x := hasFDerivAt_potOf hσ hσc
  have hu1 : ContDiff ℝ 1 (potOf σ) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hdu x).differentiableAt, ?_⟩
    have : fderiv ℝ (potOf σ) = fun x => -(innerSL ℝ (fieldOf σ x)) := funext fun x => (hdu x).fderiv
    rw [this]
    exact ((innerSL ℝ).continuous.comp hGσ).neg
  -- the identity for each cutoff radius
  have hid : ∀ R : ℝ, 0 < R →
      (∫ x, (1 - cutoff R x) * ⟪fieldOf σ x, fieldOf ρ x⟫) +
        (∫ x, potOf σ x * fderiv ℝ (cutoff R) x (fieldOf ρ x)) =
      4 * Real.pi * ∫ y, ρ y * ((1 - cutoff R y) * potOf σ y) := by
    intro R hR
    have hcut : ContDiff ℝ 1 (cutoff R) := contDiff_cutoff hR
    have hφ : ContDiff ℝ 1 (fun x => (1 - cutoff R x) * potOf σ x) :=
      (contDiff_const.sub hcut).mul hu1
    have hφc : HasCompactSupport (fun x => (1 - cutoff R x) * potOf σ x) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) (fun x hx => ?_)
      have : R < ‖x‖ := by simpa using hx
      rw [cutoff_eq_one hR this.le]; simp
    have wd := weak_div hρ hρc hφ hφc
    have hpt : ∀ x, fderiv ℝ (fun x => (1 - cutoff R x) * potOf σ x) x (fieldOf ρ x) =
        -((1 - cutoff R x) * ⟪fieldOf σ x, fieldOf ρ x⟫ +
          potOf σ x * fderiv ℝ (cutoff R) x (fieldOf ρ x)) := by
      intro x
      have hχ : HasFDerivAt (fun x => 1 - cutoff R x) (-fderiv ℝ (cutoff R) x) x :=
        ((hcut.differentiable one_ne_zero x).hasFDerivAt).const_sub 1
      have h : HasFDerivAt (fun x => (1 - cutoff R x) * potOf σ x) _ x := hχ.mul (hdu x)
      rw [h.fderiv]
      simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hcont1 : Continuous (fun x => (1 - cutoff R x) * ⟪fieldOf σ x, fieldOf ρ x⟫) :=
      (continuous_const.sub hcut.continuous).mul (hGσ.inner hGρ)
    have ha : Integrable (fun x => (1 - cutoff R x) * ⟪fieldOf σ x, fieldOf ρ x⟫) := by
      refine hint.norm.mono' hcont1.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => ?_))
      rw [norm_mul]
      have h0 : 0 ≤ 1 - cutoff R x := sub_nonneg.mpr (cutoff_le_one R x)
      have h1 : 1 - cutoff R x ≤ 1 := by linarith [cutoff_nonneg R x]
      rw [Real.norm_of_nonneg h0]
      calc (1 - cutoff R x) * ‖⟪fieldOf σ x, fieldOf ρ x⟫‖ ≤ 1 * ‖⟪fieldOf σ x, fieldOf ρ x⟫‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = _ := one_mul _
    have hcont2 : Continuous (fun x => potOf σ x * fderiv ℝ (cutoff R) x (fieldOf ρ x)) :=
      hu1.continuous.mul ((hcut.continuous_fderiv one_ne_zero).clm_apply hGρ)
    have hb : Integrable (fun x => potOf σ x * fderiv ℝ (cutoff R) x (fieldOf ρ x)) := by
      refine hcont2.integrable_of_hasCompactSupport (HasCompactSupport.intro
        (isCompact_closedBall (0 : Space) R) (fun x hx => ?_))
      have : R < ‖x‖ := by simpa using hx
      rw [fderiv_cutoff_eq_zero_of_gt hR this]; simp
    simp_rw [hpt] at wd
    rw [integral_neg, integral_add ha hb] at wd
    linarith
  -- limit `R → ∞`
  have T1 : Tendsto (fun R : ℝ => ∫ x, (1 - cutoff R x) * ⟪fieldOf σ x, fieldOf ρ x⟫) atTop
      (𝓝 (∫ x, ⟪fieldOf σ x, fieldOf ρ x⟫)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖⟪fieldOf σ x, fieldOf ρ x⟫‖) ?_ ?_ hint.norm ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact ((continuous_const.sub (contDiff_cutoff hR).continuous).mul
        (hGσ.inner hGρ)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      refine Filter.Eventually.of_forall (fun x => ?_)
      rw [norm_mul]
      have h0 : 0 ≤ 1 - cutoff R x := sub_nonneg.mpr (cutoff_le_one R x)
      have h1 : 1 - cutoff R x ≤ 1 := by linarith [cutoff_nonneg R x]
      rw [Real.norm_of_nonneg h0]
      calc (1 - cutoff R x) * ‖⟪fieldOf σ x, fieldOf ρ x⟫‖ ≤ 1 * ‖⟪fieldOf σ x, fieldOf ρ x⟫‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = _ := one_mul _
    · refine Filter.Eventually.of_forall (fun x => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * ‖x‖ + 1)] with R hR
      have hRp : 0 < R := by linarith [norm_nonneg x]
      rw [cutoff_eq_zero hRp (by linarith)]; simp
  have T2 : Tendsto (fun R : ℝ => ∫ x, potOf σ x * fderiv ℝ (cutoff R) x (fieldOf ρ x)) atTop (𝓝 0) := by
    set K1 : ℝ := 128 * mσ * mρ * (cutLip : ℝ) with hK1
    have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
    have hbd : ∀ R : ℝ, 2 * r0 < R → ‖∫ x, potOf σ x * fderiv ℝ (cutoff R) x (fieldOf ρ x)‖ ≤
        K1 * (32 * Real.pi / 3) / R := by
      intro R hR
      have hRp : 0 < R := by linarith
      set g : Space → ℝ := (ball (0 : Space) (2 * R)).indicator (fun _ => K1 / R ^ 4) with hg
      have hgi : Integrable g := (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const measure_ball_lt_top.ne)
      have hle := norm_integral_le_of_norm_le hgi (μ := (volume : Measure Space))
        (f := fun x => potOf σ x * fderiv ℝ (cutoff R) x (fieldOf ρ x))
        (Filter.Eventually.of_forall (fun x => ?_))
      · refine hle.trans (le_of_eq ?_)
        rw [hg, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
        have hvol : (volume (ball (0 : Space) (2 * R))).toReal = (2 * R) ^ 3 * (Real.pi * 4 / 3) := by
          rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
        unfold Measure.real
        rw [hvol]; field_simp; ring
      · by_cases hx : R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R
        · have hxball : x ∈ ball (0 : Space) (2 * R) := by
            rw [mem_ball_zero_iff]; linarith [hx.2]
          rw [hg, Set.indicator_of_mem hxball]
          have hxr0 : r0 < ‖x‖ := by linarith [hx.1]
          have hxp : 0 < ‖x‖ := lt_trans hr0pos hxr0
          have hu : |potOf σ x| ≤ 2 * mσ / ‖x‖ :=
            abs_potOf_le_far hσ.continuous hσc hRσ hsσ (by
              have := le_max_right Rρ Rσ; rw [hr0] at hxr0; linarith)
          have hG : ‖fieldOf ρ x‖ ≤ 4 * mρ / ‖x‖ ^ 2 :=
            norm_fieldOf_le_far hρ hρc hRρ hsρ (by
              have := le_max_left Rρ Rσ; rw [hr0] at hxr0; linarith)
          have hdc : ‖fderiv ℝ (cutoff R) x‖ ≤ 2 * cutLip / R := norm_fderiv_cutoff_le hRp x
          have h1 : 2 * mσ / ‖x‖ ≤ 4 * mσ / R := by
            rw [div_le_div_iff₀ hxp hRp]; nlinarith [hx.1]
          have h2 : 4 * mρ / ‖x‖ ^ 2 ≤ 16 * mρ / R ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : R ^ 2 ≤ 4 * ‖x‖ ^ 2 := by nlinarith [hx.1]
            nlinarith
          have h3 : ‖fderiv ℝ (cutoff R) x (fieldOf ρ x)‖ ≤ (2 * cutLip / R) * (16 * mρ / R ^ 2) :=
            ((fderiv ℝ (cutoff R) x).le_opNorm _).trans
              (mul_le_mul hdc (hG.trans h2) (norm_nonneg _) (by positivity))
          rw [norm_mul, Real.norm_eq_abs]
          calc |potOf σ x| * ‖fderiv ℝ (cutoff R) x (fieldOf ρ x)‖
              ≤ (4 * mσ / R) * ((2 * cutLip / R) * (16 * mρ / R ^ 2)) :=
                mul_le_mul (hu.trans h1) h3 (norm_nonneg _) (by positivity)
            _ = K1 / R ^ 4 := by rw [hK1]; field_simp; ring
        · have hzero : fderiv ℝ (cutoff R) x = 0 := by
            by_cases h : R / 2 ≤ ‖x‖
            · exact fderiv_cutoff_eq_zero_of_gt hRp (by
                by_contra hh; exact hx ⟨h, not_lt.mp hh⟩)
            · exact fderiv_cutoff_eq_zero_of_lt hRp (not_le.mp h)
          rw [hzero]
          simp only [zero_apply, mul_zero, norm_zero]
          rw [hg]; exact Set.indicator_nonneg (fun _ _ => by positivity) _
    have hlim : Tendsto (fun R : ℝ => K1 * (32 * Real.pi / 3) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (2 * r0)] with R hR using hbd R hR
  have T3 : ∀ᶠ R : ℝ in atTop, 4 * Real.pi * ∫ y, ρ y * ((1 - cutoff R y) * potOf σ y) =
      4 * Real.pi * ∫ y, ρ y * potOf σ y := by
    filter_upwards [eventually_gt_atTop (2 * Rρ)] with R hR
    have hRp : 0 < R := by linarith
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    show ρ y * ((1 - cutoff R y) * potOf σ y) = ρ y * potOf σ y
    by_cases hy : ρ y = 0
    · simp [hy]
    · have := hsρ y hy
      rw [cutoff_eq_zero hRp (by linarith)]; simp
  have hT := T1.add T2
  rw [add_zero] at hT
  have hconst : Tendsto (fun R : ℝ => (∫ x, (1 - cutoff R x) * ⟪fieldOf σ x, fieldOf ρ x⟫) +
      ∫ x, potOf σ x * fderiv ℝ (cutoff R) x (fieldOf ρ x)) atTop
      (𝓝 (4 * Real.pi * ∫ y, ρ y * potOf σ y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [T3, eventually_gt_atTop (0 : ℝ)] with R h3 hR
    rw [hid R hR, h3]
  exact tendsto_nhds_unique hT hconst

end Newton

end TerminalFieldCoulomb.Glassey.Analytic
