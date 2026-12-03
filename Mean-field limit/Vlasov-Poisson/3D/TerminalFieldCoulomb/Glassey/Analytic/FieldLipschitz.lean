import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Glassey.Analytic.RadialKernel
import TerminalFieldCoulomb.Glassey.Analytic.KernelCutoff
import TerminalFieldCoulomb.Glassey.Analytic.FieldDerivative

/-!
# Differentiability of `K * ρ` for a Lipschitz density (Glassey §4.2.5, Batt's classical fact)

For `ρ` continuous, integrable and `Λ`-Lipschitz, the regularised derivatives
`G_ε(x) = ∫ ρ(y) DΦ_ε(x - y) dy` (`Φ_ε = θ_ε K`) satisfy the uniform Cauchy estimate
`‖G_ε(x) - G_d(x)‖ ≤ 8π c₀ Λ d` for `0 < ε ≤ d` (because `∫ DΦ_ε - DΦ_d = 0` and
`|ρ(y) - ρ(x)| ≤ Λ |x - y|`), while `K * ρ - Φ_ε * ρ → 0`.  Hence `K * ρ` is Fréchet differentiable
with derivative `lim_{ε→0} G_ε`, and the derivative is jointly continuous in parameters
as a uniform limit of continuous functions.  This replaces the principal-value formula with the
`-ρ/3` diagonal term by an equivalent route (same conclusion, same constants' dependence).
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

/-- `G_ε(x) = ∫ ρ(y) DΦ_ε(x - y) dy`: the derivative of the smooth part of the field. -/
noncomputable def smDeriv (ρ : Space → ℝ) (ε : ℝ) (x : Space) : Space →L[ℝ] Space :=
  ∫ y, ρ y • fderiv ℝ (cutKernel ε) (x - y)

/-- The absolute constant `c₀ = 4 + 2 cutLip`. -/
noncomputable def kernC : ℝ := 4 + 2 * (cutLip : ℝ)

theorem kernC_nonneg : 0 ≤ kernC := by unfold kernC; positivity

theorem norm_fderiv_cutKernel_le_inv {d : ℝ} (hd : 0 < d) (z : Space) :
    ‖fderiv ℝ (cutKernel d) z‖ ≤ kernC * (‖z‖ ^ 3)⁻¹ := by
  refine (norm_fderiv_cutKernel_le hd z).trans ?_
  unfold kernC
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h : ‖z‖ ∈ Ici (d / 2)
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; positivity

theorem norm_fderiv_cutKernel_le_const {d : ℝ} (hd : 0 < d) (z : Space) :
    ‖fderiv ℝ (cutKernel d) z‖ ≤ kernC * ((d / 2) ^ 3)⁻¹ := by
  refine (norm_fderiv_cutKernel_le hd z).trans ?_
  unfold kernC
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h : ‖z‖ ∈ Ici (d / 2)
  · rw [Set.indicator_of_mem h]
    exact inv_anti₀ (by positivity) (by gcongr; exact h)
  · rw [Set.indicator_of_notMem h]; positivity

theorem integrable_smDeriv {ρ : Space → ℝ} (hρ : Continuous ρ) (hint : Integrable ρ) {ε : ℝ}
    (hε : 0 < ε) (x : Space) :
    Integrable (fun y => ρ y • fderiv ℝ (cutKernel ε) (x - y)) := by
  refine (hint.norm.mul_const (kernC * ((ε / 2) ^ 3)⁻¹)).mono' ?_
    (Filter.Eventually.of_forall (fun y => ?_))
  · exact hρ.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ (cutKernel ε)).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_cutKernel_le_const hε _) (norm_nonneg _)

/-- `Φ_ε - Φ_d` vanishes for `‖z‖ ≥ d` when `ε ≤ d`. -/
theorem cutKernel_sub_eq_zero {ε d : ℝ} (hε : 0 < ε) (hεd : ε ≤ d) {z : Space} (hz : d ≤ ‖z‖) :
    cutKernel ε z - cutKernel d z = 0 := by
  have hd : 0 < d := lt_of_lt_of_le hε hεd
  unfold cutKernel
  rw [cutoff_eq_one hε (hεd.trans hz), cutoff_eq_one hd hz, sub_self]

theorem fderiv_cutKernel_sub_eq_zero {ε d : ℝ} (hε : 0 < ε) (hεd : ε ≤ d) {z : Space}
    (hz : d < ‖z‖) : fderiv ℝ (cutKernel ε) z - fderiv ℝ (cutKernel d) z = 0 := by
  have hd : 0 < d := lt_of_lt_of_le hε hεd
  have h : (fun w => cutKernel ε w - cutKernel d w) =ᶠ[𝓝 z] fun _ => (0 : Space) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact cutKernel_sub_eq_zero hε hεd (le_of_lt hw)
  have hd1 : DifferentiableAt ℝ (cutKernel ε) z := ((contDiff_cutKernel hε).differentiable one_ne_zero) z
  have hd2 : DifferentiableAt ℝ (cutKernel d) z := ((contDiff_cutKernel hd).differentiable one_ne_zero) z
  rw [← fderiv_sub hd1 hd2]
  change fderiv ℝ (fun w => cutKernel ε w - cutKernel d w) z = 0
  rw [h.fderiv_eq (𝕜 := ℝ)]
  simp

/-- `∫ (DΦ_ε - DΦ_d) = 0`. -/
theorem integral_fderiv_cutKernel_sub {ε d : ℝ} (hε : 0 < ε) (hεd : ε ≤ d) :
    ∫ z, (fderiv ℝ (cutKernel ε) z - fderiv ℝ (cutKernel d) z) = 0 := by
  have hd : 0 < d := lt_of_lt_of_le hε hεd
  set Ψ : Space → Space := fun z => cutKernel ε z - cutKernel d z with hΨ
  have hΨc : ContDiff ℝ 1 Ψ := (contDiff_cutKernel hε).sub (contDiff_cutKernel hd)
  have hΨcs : HasCompactSupport Ψ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) d) (fun z hz => ?_)
    exact cutKernel_sub_eq_zero hε hεd (by simpa using not_le.mp (by simpa using hz) |>.le)
  have hfd : ∀ z, fderiv ℝ Ψ z = fderiv ℝ (cutKernel ε) z - fderiv ℝ (cutKernel d) z := by
    intro z
    exact fderiv_sub (((contDiff_cutKernel hε).differentiable one_ne_zero) z)
      (((contDiff_cutKernel hd).differentiable one_ne_zero) z)
  simp_rw [← hfd]
  have hcont : Continuous (fun z => fderiv ℝ Ψ z) := hΨc.continuous_fderiv one_ne_zero
  have hcs : HasCompactSupport (fun z => fderiv ℝ Ψ z) := hΨcs.fderiv (𝕜 := ℝ)
  have hint : Integrable (fun z => fderiv ℝ Ψ z) := hcont.integrable_of_hasCompactSupport hcs
  refine ContinuousLinearMap.ext (fun w => ?_)
  rw [ContinuousLinearMap.integral_apply hint w]
  have hI : Integrable (fun z => fderiv ℝ Ψ z w) :=
    (ContinuousLinearMap.apply ℝ Space w).integrable_comp hint
  have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := (volume : Measure Space)) (f := fun _ : Space => (1 : ℝ)) (g := Ψ) (v := w)
    (by simp) (by simpa using hI)
    (by simpa using hΨc.continuous.integrable_of_hasCompactSupport hΨcs)
    (fun x _ => differentiableAt_const _)
    (fun x _ => (hΨc.differentiable one_ne_zero) x)
  simpa using key

theorem lipschitz_nonneg {ρ : Space → ℝ} {Λ : ℝ}
    (hΛ : ∀ y y', |ρ y - ρ y'| ≤ Λ * ‖y - y'‖) : 0 ≤ Λ := by
  have := hΛ (EuclideanSpace.single 0 1) 0
  simp at this
  exact (abs_nonneg _).trans this

/-- **Uniform Cauchy estimate** for the regularised derivatives of the field of a Lipschitz density. -/
theorem norm_smDeriv_sub_le {ρ : Space → ℝ} (hρ : Continuous ρ) (hint : Integrable ρ) {Λ : ℝ}
    (hΛ : ∀ y y', |ρ y - ρ y'| ≤ Λ * ‖y - y'‖) {ε d : ℝ} (hε : 0 < ε) (hεd : ε ≤ d) (x : Space) :
    ‖smDeriv ρ ε x - smDeriv ρ d x‖ ≤ 8 * Real.pi * kernC * Λ * d := by
  have hd : 0 < d := lt_of_lt_of_le hε hεd
  have hΛ0 := lipschitz_nonneg hΛ
  set Δ : Space → Space →L[ℝ] Space :=
    fun z => fderiv ℝ (cutKernel ε) z - fderiv ℝ (cutKernel d) z with hΔ
  have hΔc : Continuous Δ :=
    ((contDiff_cutKernel hε).continuous_fderiv one_ne_zero).sub
      ((contDiff_cutKernel hd).continuous_fderiv one_ne_zero)
  have hΔ0 : ∀ z, d < ‖z‖ → Δ z = 0 := fun z hz => fderiv_cutKernel_sub_eq_zero hε hεd hz
  have hΔcs : HasCompactSupport Δ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) d) (fun z hz => ?_)
    exact hΔ0 z (by simpa using hz)
  have hΔint : Integrable Δ := hΔc.integrable_of_hasCompactSupport hΔcs
  have hΔshift : Integrable (fun y => Δ (x - y)) := hΔint.comp_sub_left x
  have hI1 := integrable_smDeriv hρ hint hε x
  have hI2 := integrable_smDeriv hρ hint hd x
  have e1 : smDeriv ρ ε x - smDeriv ρ d x = ∫ y, ρ y • Δ (x - y) := by
    unfold smDeriv
    rw [← integral_sub hI1 hI2]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    simp only [hΔ, smul_sub]
  have hI3 : Integrable (fun y => ρ y • Δ (x - y)) := by
    refine (hI1.sub hI2).congr (Filter.Eventually.of_forall (fun y => ?_))
    simp only [hΔ, smul_sub, Pi.sub_apply]
  have hI4 : Integrable (fun y => ρ x • Δ (x - y)) := hΔshift.smul (ρ x)
  have e2 : ∫ y, ρ y • Δ (x - y) = ∫ y, (ρ y - ρ x) • Δ (x - y) := by
    have h0 : ∫ y, ρ x • Δ (x - y) = 0 := by
      rw [integral_smul, integral_sub_left_eq_self (fun z => Δ z) volume x]
      have : ∫ z, Δ z = 0 := integral_fderiv_cutKernel_sub hε hεd
      rw [this, smul_zero]
    have : ∀ y, ρ y • Δ (x - y) = (ρ y - ρ x) • Δ (x - y) + ρ x • Δ (x - y) := by
      intro y; module
    simp_rw [this]
    rw [integral_add ((hI3.sub hI4).congr (Filter.Eventually.of_forall (fun y => by
      exact (sub_smul _ _ _).symm))) hI4, h0, add_zero]
  have hbd : ∀ y, ‖(ρ y - ρ x) • Δ (x - y)‖ ≤ (2 * kernC * Λ) * nearTrunc d (x - y) := by
    intro y
    rw [norm_smul, Real.norm_eq_abs]
    set z := x - y with hz
    by_cases hzd : ‖z‖ ≤ d
    · have hnt : nearTrunc d z = (‖z‖ ^ 2)⁻¹ := by
        unfold nearTrunc; rw [Set.indicator_of_mem (show ‖z‖ ∈ Iic d from hzd)]
      rw [hnt]
      by_cases hz0 : z = 0
      · have : y = x := by rw [hz] at hz0; exact (sub_eq_zero.mp hz0).symm
        subst this
        simp only [sub_self, abs_zero, zero_mul]
        have := kernC_nonneg
        positivity
      · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have h1 : |ρ y - ρ x| ≤ Λ * ‖z‖ := by
          have := hΛ y x
          rwa [show ‖y - x‖ = ‖z‖ by rw [hz, norm_sub_rev]] at this
        have h2 : ‖Δ z‖ ≤ 2 * kernC * (‖z‖ ^ 3)⁻¹ := by
          calc ‖Δ z‖ ≤ ‖fderiv ℝ (cutKernel ε) z‖ + ‖fderiv ℝ (cutKernel d) z‖ := norm_sub_le _ _
            _ ≤ kernC * (‖z‖ ^ 3)⁻¹ + kernC * (‖z‖ ^ 3)⁻¹ :=
                add_le_add (norm_fderiv_cutKernel_le_inv hε z) (norm_fderiv_cutKernel_le_inv hd z)
            _ = _ := by ring
        calc |ρ y - ρ x| * ‖Δ z‖ ≤ (Λ * ‖z‖) * (2 * kernC * (‖z‖ ^ 3)⁻¹) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = (2 * kernC * Λ) * (‖z‖ ^ 2)⁻¹ := by field_simp
    · have hnt : nearTrunc d z = 0 := by
        unfold nearTrunc; exact Set.indicator_of_notMem (show ‖z‖ ∉ Iic d from hzd) _
      rw [hΔ0 z (not_le.mp hzd), hnt]; simp
  have hnearint : Integrable (fun y => (2 * kernC * Λ) * nearTrunc d (x - y)) :=
    ((integrable_nearTrunc d).comp_sub_left x).const_mul _
  have hI5 : Integrable (fun y => (ρ y - ρ x) • Δ (x - y)) :=
    hnearint.mono' ((hρ.sub continuous_const).aestronglyMeasurable.smul
      (hΔc.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun y => by
        exact hbd y))
  rw [e1, e2]
  calc ‖∫ y, (ρ y - ρ x) • Δ (x - y)‖ ≤ ∫ y, (2 * kernC * Λ) * nearTrunc d (x - y) :=
        norm_integral_le_of_norm_le hnearint (Filter.Eventually.of_forall hbd)
    _ = 8 * Real.pi * kernC * Λ * d := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun z => nearTrunc d z) volume x,
          integral_nearTrunc hd]
        ring

theorem norm_nrPart_le {ρ : Space → ℝ} {Λ : ℝ}
    (hΛ : ∀ y y', |ρ y - ρ y'| ≤ Λ * ‖y - y'‖) {ε : ℝ} (hε : 0 < ε)
    (x : Space) : ‖nrPart ε ρ x‖ ≤ (|ρ x| + Λ * ε) * (4 * Real.pi * ε) := by
  have hΛ0 := lipschitz_nonneg hΛ
  have hbd : ∀ z, ‖ρ (x - z) • innerKernel ε z‖ ≤ (|ρ x| + Λ * ε) * nearTrunc ε z := by
    intro z
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hz : ‖z‖ ≤ ε
    · have h1 : |ρ (x - z)| ≤ |ρ x| + Λ * ε := by
        have := hΛ (x - z) x
        rw [show x - z - x = -z by abel, norm_neg] at this
        have h3 : |ρ (x - z)| ≤ |ρ x| + |ρ (x - z) - ρ x| := by
          calc |ρ (x - z)| = |ρ x + (ρ (x - z) - ρ x)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have : Λ * ‖z‖ ≤ Λ * ε := mul_le_mul_of_nonneg_left hz hΛ0
        linarith [hΛ (x - z) x, show ‖x - z - x‖ = ‖z‖ by rw [show x - z - x = -z by abel, norm_neg]]
      exact mul_le_mul h1 (norm_innerKernel_le hε z) (norm_nonneg _) (by positivity)
    · have hnt : nearTrunc ε z = 0 := by
        unfold nearTrunc; exact Set.indicator_of_notMem (show ‖z‖ ∉ Iic ε from hz) _
      have := norm_innerKernel_le hε z
      rw [hnt] at this
      have h0 : ‖innerKernel ε z‖ = 0 := le_antisymm this (norm_nonneg _)
      rw [h0, hnt]; simp
  have hint : Integrable (fun z => (|ρ x| + Λ * ε) * nearTrunc ε z) :=
    (integrable_nearTrunc ε).const_mul _
  unfold nrPart
  calc _ ≤ ∫ z, (|ρ x| + Λ * ε) * nearTrunc ε z := norm_integral_le_of_norm_le hint
        (Filter.Eventually.of_forall hbd)
    _ = _ := by rw [integral_const_mul, integral_nearTrunc hε]

/-- **Classical differentiability of the Newtonian field of a Lipschitz density** (Batt; supporting estimate
`g_field_derivative`). For `ρ` continuous, integrable and `Λ`-Lipschitz, `K * ρ` is Fréchet
differentiable everywhere, with derivative `D x = lim_{ε→0} ∫ ρ(y) DΦ_ε(x - y) dy` and
`‖D x - ∫ ρ(y) DΦ_d(x - y) dy‖ ≤ 8π c₀ Λ d` for every `d > 0`. -/
theorem exists_hasFDerivAt_fieldOf_lipschitz {ρ : Space → ℝ} (hρ : Continuous ρ)
    (hint : Integrable ρ) {Λ : ℝ} (hΛ : ∀ y y', |ρ y - ρ y'| ≤ Λ * ‖y - y'‖) :
    ∃ D : Space → Space →L[ℝ] Space, (∀ x, HasFDerivAt (fieldOf ρ) (D x) x) ∧
      ∀ x, ∀ d : ℝ, 0 < d → ‖D x - smDeriv ρ d x‖ ≤ 8 * Real.pi * kernC * Λ * d := by
  have hΛ0 := lipschitz_nonneg hΛ
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have hepos : ∀ n, 0 < e n := fun n => by show 0 < 1 / ((n : ℝ) + 1); positivity
  have heanti : ∀ m n, n ≤ m → e m ≤ e n := fun m n h => by
    simp only [he]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  have hetend : Tendsto e atTop (𝓝 0) := by
    simp only [he]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  have : CompleteSpace (Space →L[ℝ] Space) := ContinuousLinearMap.instCompleteSpace
  set C : ℝ := 8 * Real.pi * kernC * Λ with hC
  have hC0 : 0 ≤ C := by have := kernC_nonneg; positivity
  set G : ℕ → Space → Space →L[ℝ] Space := fun n x => smDeriv ρ (e n) x with hG
  have hcauchy : ∀ x, CauchySeq (fun n => G n x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε' hε'
    obtain ⟨N, hN⟩ := (hetend.eventually (gt_mem_nhds (show (0 : ℝ) < ε' / (C + 1) by positivity))).exists
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have := norm_smDeriv_sub_le hρ hint hΛ (hepos n) (heanti n N hn) x
    refine lt_of_le_of_lt this ?_
    calc C * e N ≤ C * (ε' / (C + 1)) := mul_le_mul_of_nonneg_left hN.le hC0
      _ < ε' := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hlim : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (limUnder atTop (fun n => G n x))) := fun x =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy x))
  set D : Space → Space →L[ℝ] Space := fun x => limUnder atTop (fun n => G n x) with hD
  have hDest : ∀ x, ∀ d : ℝ, 0 < d → ‖D x - smDeriv ρ d x‖ ≤ C * d := by
    intro x d hd
    have h1 : Tendsto (fun n => ‖G n x - smDeriv ρ d x‖) atTop (𝓝 ‖D x - smDeriv ρ d x‖) :=
      ((hlim x).sub_const _).norm
    refine le_of_tendsto h1 ?_
    filter_upwards [hetend.eventually (gt_mem_nhds hd)] with n hn
    exact norm_smDeriv_sub_le hρ hint hΛ (hepos n) hn.le x
  refine ⟨D, ?_, fun x d hd => by simpa [hC] using hDest x d hd⟩
  -- uniform convergence of the derivatives
  have hunif : TendstoUniformly G D atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε' hε'
    filter_upwards [hetend.eventually (gt_mem_nhds (show (0 : ℝ) < ε' / (C + 1) by positivity))]
      with n hn x
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (hDest x (e n) (hepos n)) ?_
    calc C * e n ≤ C * (ε' / (C + 1)) := mul_le_mul_of_nonneg_left hn.le hC0
      _ < ε' := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hf : ∀ n x, HasFDerivAt (smPart (e n) ρ) (G n x) x := fun n x =>
    hasFDerivAt_smPart hρ hint (hepos n) x
  have hfg : ∀ x, Tendsto (fun n => smPart (e n) ρ x) atTop (𝓝 (fieldOf ρ x)) := by
    intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun n => (|ρ x| + Λ * e n) * (4 * Real.pi * e n)) atTop (𝓝 0) := by
      have : Tendsto (fun n => (|ρ x| + Λ * e n) * (4 * Real.pi * e n)) atTop
          (𝓝 ((|ρ x| + Λ * 0) * (4 * Real.pi * 0))) :=
        (tendsto_const_nhds.add (hetend.const_mul Λ)).mul (hetend.const_mul (4 * Real.pi))
      simpa using this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
    have : fieldOf ρ x - smPart (e n) ρ x = nrPart (e n) ρ x := by
      rw [fieldOf_eq_add hρ hint (hepos n) x]; abel
    rw [norm_sub_rev, this]
    exact norm_nrPart_le hΛ (hepos n) x
  intro x
  exact hasFDerivAt_of_tendstoUniformly hunif hf hfg x

/-- Middle and far zones: `‖∫ ρ(y) DΦ_d(x - y) dy‖ ≤ c₀ (4π (1 + ln(R/d)) M + R⁻³ ‖ρ‖₁)`. -/
theorem norm_smDeriv_le {ρ : Space → ℝ} (hint : Integrable ρ) {x : Space}
    {d R M : ℝ} (hd : 0 < d) (hdR : d ≤ R) (hM : ∀ y, ‖x - y‖ ≤ R → |ρ y| ≤ M) :
    ‖smDeriv ρ d x‖ ≤
      kernC * (4 * Real.pi * (1 + Real.log (R / d)) * M + (R ^ 3)⁻¹ * ∫ y, ‖ρ y‖) := by
  have hR : 0 < R := lt_of_lt_of_le hd hdR
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (by simp; exact hR.le))
  have hc0 := kernC_nonneg
  have hmidint : Integrable (fun y => midTrunc (d / 2) R (x - y)) :=
    (integrable_midTrunc (half_pos hd) R).comp_sub_left x
  have hbint : Integrable (fun y => kernC * M * midTrunc (d / 2) R (x - y) +
      kernC * (R ^ 3)⁻¹ * ‖ρ y‖) :=
    (hmidint.const_mul _).add (hint.norm.const_mul _)
  have hb := norm_integral_le_of_norm_le hbint
    (μ := (volume : Measure Space))
    (f := fun y => ρ y • fderiv ℝ (cutKernel d) (x - y))
    (Filter.Eventually.of_forall (fun y => by
      have := norm_smul_fderiv_cutKernel_le hd hdR (x := x) (y := y) hM
      unfold kernC
      exact this))
  rw [integral_add (hmidint.const_mul _) (hint.norm.const_mul _), integral_const_mul,
    integral_const_mul,
    integral_sub_left_eq_self (fun z => midTrunc (d / 2) R z) volume x,
    integral_midTrunc (half_pos hd) (by linarith)] at hb
  have hlog : Real.log (R / (d / 2)) ≤ 1 + Real.log (R / d) := by
    have : R / (d / 2) = 2 * (R / d) := by field_simp
    rw [this, Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_two_lt_d9
    linarith
  have h4 : kernC * M * (4 * Real.pi * Real.log (R / (d / 2))) ≤
      kernC * M * (4 * Real.pi * (1 + Real.log (R / d))) := by gcongr
  unfold smDeriv
  calc _ ≤ _ := hb
    _ ≤ kernC * M * (4 * Real.pi * (1 + Real.log (R / d))) + kernC * (R ^ 3)⁻¹ * ∫ y, ‖ρ y‖ := by
        linarith
    _ = _ := by ring

/-- **(4.23), general Lipschitz density** (supporting estimate `g_field_derivative`), in the exact shape
requested by the classical lane. -/
theorem field_derivative_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : Space → ℝ) (S L : ℝ) (x : Space) (d R : ℝ), (∀ y, 0 ≤ ρ y) →
      Integrable ρ → (∀ y y', |ρ y - ρ y'| ≤ L * ‖y - y'‖) → (∀ y, ‖y - x‖ ≤ R → ρ y ≤ S) →
      0 < d → d ≤ R →
      DifferentiableAt ℝ (fun x' => ∫ y, ρ y • coulombForce (x' - y)) x ∧
      ‖fderiv ℝ (fun x' => ∫ y, ρ y • coulombForce (x' - y)) x‖ ≤
        C * ((1 + Real.log (R / d)) * S + d * L + R ^ (-3 : ℤ) * ∫ y, ρ y) := by
  have hc0 := kernC_nonneg
  refine ⟨8 * Real.pi * kernC + 4 * Real.pi * kernC + kernC, by positivity, ?_⟩
  intro ρ S L x d R hρ0 hint hL hS hd hdR
  have hL0 := lipschitz_nonneg hL
  have hcont : Continuous ρ := by
    have : LipschitzWith (Real.toNNReal L) ρ := by
      refine LipschitzWith.of_dist_le_mul (fun y y' => ?_)
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL0]
      exact hL y y'
    exact this.continuous
  have hR : 0 < R := lt_of_lt_of_le hd hdR
  obtain ⟨D, hD, hDest⟩ := exists_hasFDerivAt_fieldOf_lipschitz hcont hint hL
  have hfun : (fun x' => ∫ y, ρ y • coulombForce (x' - y)) = fieldOf ρ := rfl
  rw [hfun]
  refine ⟨(hD x).differentiableAt, ?_⟩
  rw [(hD x).fderiv]
  have hM : ∀ y, ‖x - y‖ ≤ R → |ρ y| ≤ S := fun y hy => by
    rw [abs_of_nonneg (hρ0 y)]; exact hS y (by rwa [norm_sub_rev])
  have hS0 : 0 ≤ S := (hρ0 x).trans (hS x (by simp; exact hR.le))
  have h1 := norm_smDeriv_le hint hd hdR hM
  have h2 := hDest x d hd
  have hI : ∫ y, ‖ρ y‖ = ∫ y, ρ y := integral_congr_ae (Filter.Eventually.of_forall (fun y => by
    simp [abs_of_nonneg (hρ0 y)]))
  have hlog : 0 ≤ Real.log (R / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hI0 : 0 ≤ ∫ y, ρ y := integral_nonneg hρ0
  have hz : R ^ (-3 : ℤ) = (R ^ 3)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [hz, ← hI]
  have hn : ‖D x‖ ≤ ‖D x - smDeriv ρ d x‖ + ‖smDeriv ρ d x‖ := by
    have := norm_add_le (D x - smDeriv ρ d x) (smDeriv ρ d x)
    simpa using this
  have hpi := Real.pi_pos
  set A := (1 + Real.log (R / d)) * S with hA
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ d * L := by positivity
  have hC0 : 0 ≤ (R ^ 3)⁻¹ * ∫ y, ‖ρ y‖ := by positivity
  have hh : 4 * Real.pi * (1 + Real.log (R / d)) * S = 4 * Real.pi * A := by rw [hA]; ring
  rw [hh] at h1
  have hk : 0 ≤ 4 * Real.pi := by positivity
  nlinarith [mul_nonneg hc0 hA0, mul_nonneg hc0 hB0, mul_nonneg hc0 hC0, mul_nonneg hk hB0,
    mul_nonneg (mul_nonneg hk hc0) hA0, mul_nonneg (mul_nonneg hk hc0) hB0,
    mul_nonneg (mul_nonneg hk hc0) hC0, mul_nonneg hk hA0, mul_nonneg hk hC0]

/-- **Field `C¹` for a family of Lipschitz compactly supported densities** (supporting estimate
`g_field_derivative`; the exact shape requested by the classical lane, UPDATE 3). -/
theorem exists_fderiv_field_family (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ) (_hT : 0 ≤ T)
    (hcont : ContinuousOn (Function.uncurry ρ) (Icc 0 T ×ˢ univ))
    (hsupp : ∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R)
    (hM : ∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M)
    (hΛ : ∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) :
    ∃ DE : ℝ → Space → Space →L[ℝ] Space,
      (∀ t ∈ Icc 0 T, ∀ x,
        HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
      ContinuousOn (Function.uncurry DE) (Icc 0 T ×ˢ univ) := by
  have hslice : ∀ t ∈ Icc 0 T, Continuous (ρ t) := by
    intro t ht
    have : ContinuousOn (fun y => Function.uncurry ρ (t, y)) univ :=
      hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y _ => ⟨ht, mem_univ y⟩)
    exact continuousOn_univ.mp this
  have hint : ∀ t ∈ Icc 0 T, Integrable (ρ t) := by
    intro t ht
    refine (hslice t ht).integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_closedBall (0 : Space) R) (fun y hy => ?_))
    by_contra hne
    exact hy (by simpa using hsupp t ht y hne)
  have hex : ∀ t, ∃ D : Space → Space →L[ℝ] Space, t ∈ Icc 0 T →
      ((∀ x, HasFDerivAt (fieldOf (ρ t)) (D x) x) ∧
        ∀ x, ∀ d : ℝ, 0 < d → ‖D x - smDeriv (ρ t) d x‖ ≤ 8 * Real.pi * kernC * Λ * d) := by
    intro t
    by_cases ht : t ∈ Icc 0 T
    · obtain ⟨D, hD1, hD2⟩ := exists_hasFDerivAt_fieldOf_lipschitz (hslice t ht) (hint t ht)
        (hΛ t ht)
      exact ⟨D, fun _ => ⟨hD1, hD2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  choose DE hDE using hex
  refine ⟨DE, fun t ht x => (hDE t ht).1 x, ?_⟩
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have hepos : ∀ n, 0 < e n := fun n => by show 0 < 1 / ((n : ℝ) + 1); positivity
  have hetend : Tendsto e atTop (𝓝 0) := by
    simp only [he]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hΛ0 : 0 ≤ Λ := by
    have := hΛ 0 ⟨le_rfl, _hT⟩
    exact lipschitz_nonneg (hΛ 0 ⟨le_rfl, _hT⟩)
  set s : Set (ℝ × Space) := Icc 0 T ×ˢ univ with hs
  set C : ℝ := 8 * Real.pi * kernC * Λ with hC
  have hC0 : 0 ≤ C := by have := kernC_nonneg; positivity
  have hunif : TendstoUniformlyOn (fun n (p : ℝ × Space) => smDeriv (ρ p.1) (e n) p.2)
      (Function.uncurry DE) atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε' hε'
    filter_upwards [hetend.eventually (gt_mem_nhds (show (0 : ℝ) < ε' / (C + 1) by positivity))]
      with n hn p hp
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((hDE p.1 hp.1).2 p.2 (e n) (hepos n)) ?_
    calc C * e n ≤ C * (ε' / (C + 1)) := mul_le_mul_of_nonneg_left hn.le hC0
      _ < ε' := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  refine hunif.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall (fun n => ?_)))
  -- continuity of the regularised derivative in `(t, x)`
  have hen := hepos n
  have hball : Integrable ((closedBall (0 : Space) R).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hbd := hball.const_mul (M * (kernC * ((e n / 2) ^ 3)⁻¹))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, _hT⟩ 0)
  have hk0 := kernC_nonneg
  have hΦc : Continuous (fun z => fderiv ℝ (cutKernel (e n)) z) :=
    (contDiff_cutKernel hen).continuous_fderiv one_ne_zero
  unfold smDeriv
  refine continuousOn_of_dominated (bound := fun y => M * (kernC * ((e n / 2) ^ 3)⁻¹) *
      (closedBall (0 : Space) R).indicator (fun _ => (1 : ℝ)) y) ?_ ?_ hbd ?_
  · intro p hp
    exact (hslice p.1 hp.1).aestronglyMeasurable.smul
      ((measurable_fderiv ℝ (cutKernel (e n))).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall (fun y => ?_)
    rw [norm_smul]
    by_cases hy : y ∈ closedBall (0 : Space) R
    · rw [Set.indicator_of_mem hy, mul_one]
      have h1 : ‖ρ p.1 y‖ ≤ M := by simpa [Real.norm_eq_abs] using hM p.1 hp.1 y
      exact mul_le_mul h1 (norm_fderiv_cutKernel_le_const hen _) (norm_nonneg _) hM0
    · rw [Set.indicator_of_notMem hy, mul_zero]
      have : ρ p.1 y = 0 := by
        by_contra hne
        exact hy (by simpa using hsupp p.1 hp.1 y hne)
      rw [this]; simp
  · refine Filter.Eventually.of_forall (fun y => ?_)
    have h1 : ContinuousOn (fun p : ℝ × Space => ρ p.1 y) s := by
      have : ContinuousOn (fun p : ℝ × Space => Function.uncurry ρ (p.1, y)) s :=
        hcont.comp (continuous_fst.prodMk continuous_const).continuousOn
          (fun p hp => ⟨hp.1, mem_univ y⟩)
      exact this
    exact h1.smul ((hΦc.comp (continuous_snd.sub continuous_const)).continuousOn)

end TerminalFieldCoulomb.Glassey.Analytic
