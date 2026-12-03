import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.Integrability
import TerminalFieldCoulomb.Glassey.Analytic.RadialKernel
import TerminalFieldCoulomb.Glassey.Analytic.KernelCutoff
import TerminalFieldCoulomb.Glassey.Analytic.LogGronwall

/-!
# Differentiability of the Newtonian field and the log-Lipschitz bound (4.23)

For `ρ ∈ C¹(ℝ³) ∩ L¹` with `‖Dρ‖ ≤ L` we prove that `x ↦ ∫ ρ(y) K(x-y) dy` is Fréchet
differentiable at every point and, for `0 < d ≤ R` and `|ρ| ≤ M` on `B̄(x,R)`,
`‖D(K*ρ)(x)‖ ≤ 4π d L + (4+2 cutLip)·(4π (1 + ln(R/d)) M + R⁻³ ‖ρ‖₁)`,
which is Glassey's (4.23) (supporting estimate `g_field_derivative`, SOURCE_GAP).

Route (deviation from the source's principal-value formula, same strength): split
`K = k_d + Φ_d` with `k_d = (1-θ_d)K` supported in `‖z‖ ≤ d` and `Φ_d = θ_d K` smooth.  The
derivative falls on `ρ` for `k_d` and on `Φ_d` for `Φ_d`; no `-ρ/3` term or principal value
is needed.
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

/-- The field `K * ρ`, `x ↦ ∫ ρ(y) K(x - y) dy`. -/
noncomputable def fieldOf (ρ : Space → ℝ) (x : Space) : Space :=
  ∫ y, ρ y • coulombForce (x - y)

theorem measurable_innerKernel (d : ℝ) (hd : 0 < d) : Measurable (innerKernel d) := by
  unfold innerKernel
  have hc : Continuous (cutoff d) := (contDiff_cutoff hd).continuous
  exact (measurable_const.sub hc.measurable).smul measurable_coulombForce'

theorem measurable_cutKernel (d : ℝ) (hd : 0 < d) : Measurable (cutKernel d) := by
  unfold cutKernel
  have hc : Continuous (cutoff d) := (contDiff_cutoff hd).continuous
  exact hc.measurable.smul measurable_coulombForce'

theorem norm_cutKernel_le {d : ℝ} (hd : 0 < d) (z : Space) :
    ‖cutKernel d z‖ ≤ ((d / 2) ^ 2)⁻¹ := by
  unfold cutKernel
  rw [norm_smul, norm_coulombForce]
  by_cases h : ‖z‖ ≤ d / 2
  · rw [cutoff_eq_zero hd h]; simp; positivity
  · have h' : d / 2 < ‖z‖ := not_le.mp h
    rw [Real.norm_of_nonneg (cutoff_nonneg d z)]
    calc cutoff d z * (‖z‖ ^ 2)⁻¹ ≤ 1 * ((d / 2) ^ 2)⁻¹ := by
          refine mul_le_mul (cutoff_le_one d z) ?_ (by positivity) zero_le_one
          exact inv_anti₀ (by positivity) (by gcongr)
      _ = _ := one_mul _

/-- Integrability of `g(x - z) k(z)` for a continuous `g` and a kernel dominated by `B ⬝ nearTrunc d`. -/
theorem integrable_comp_smul_near {g : Space → ℝ} (hg : Continuous g) {k : Space → Space}
    (hk : Measurable k) {d B : ℝ} (hB : ∀ z, ‖k z‖ ≤ B * nearTrunc d z) (x : Space) :
    Integrable (fun z => g (x - z) • k z) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ z, ‖z‖ ≤ d → ‖g (x - z)‖ ≤ M := by
    have hcomp : IsCompact (closedBall (0 : Space) d) := isCompact_closedBall _ _
    obtain ⟨M, hM⟩ := (hcomp.image (hg.comp (continuous_const.sub continuous_id))).isBounded.exists_norm_le
    exact ⟨M, fun z hz => hM _ ⟨z, by simpa using hz, rfl⟩⟩
  have hM0 : ∀ z, ‖z‖ ≤ d → 0 ≤ M := fun z hz => (norm_nonneg _).trans (hM z hz)
  have hint : Integrable (fun z => (|M| * |B|) * nearTrunc d z) := by
    exact (integrable_nearTrunc d).const_mul _
  refine hint.mono' ?_ (Filter.Eventually.of_forall (fun z => ?_))
  · exact ((hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).smul hk.aestronglyMeasurable
  · rw [norm_smul]
    by_cases hz : ‖z‖ ≤ d
    · have h1 := hM z hz
      have h2 := hB z
      have h3 : ‖k z‖ ≤ |B| * nearTrunc d z := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (nearTrunc_nonneg _ _))
      calc ‖g (x - z)‖ * ‖k z‖ ≤ |M| * (|B| * nearTrunc d z) :=
            mul_le_mul (h1.trans (le_abs_self M)) h3 (norm_nonneg _) (abs_nonneg _)
        _ = _ := by ring
    · have h0 : nearTrunc d z = 0 := by
        unfold nearTrunc
        exact Set.indicator_of_notMem (show ‖z‖ ∉ Iic d from hz) _
      have hk0 : ‖k z‖ ≤ 0 := by
        have := hB z
        rwa [h0, mul_zero] at this
      have : ‖k z‖ = 0 := le_antisymm hk0 (norm_nonneg _)
      rw [this, mul_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (nearTrunc_nonneg _ _)

/-- Mid-range radial majorant `‖z‖⁻³ 1_{a ≤ ‖z‖ ≤ R}`. -/
noncomputable def midTrunc (a R : ℝ) (z : Space) : ℝ :=
  (Icc a R).indicator (fun r : ℝ => (r ^ 3)⁻¹) ‖z‖

theorem midTrunc_nonneg {a : ℝ} (ha : 0 ≤ a) (R : ℝ) (z : Space) : 0 ≤ midTrunc a R z :=
  Set.indicator_nonneg (fun r hr => by have : 0 ≤ r := ha.trans hr.1; positivity) _

theorem integrable_midTrunc {a : ℝ} (ha : 0 < a) (R : ℝ) : Integrable (midTrunc a R) := by
  unfold midTrunc
  rw [integrable_fun_norm_space]
  have h : IntegrableOn (fun r : ℝ => r⁻¹) (Icc a R) := by
    by_cases hR : a ≤ R
    · exact (continuousOn_inv₀.mono (fun r hr => (lt_of_lt_of_le ha hr.1).ne')).integrableOn_Icc
    · simp [Icc_eq_empty hR]
  have h2 := (h.integrable_indicator measurableSet_Icc).integrableOn (s := Ioi 0)
  refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : 0 < r := hr
  by_cases hm : r ∈ Icc a R
  · simp only [Set.indicator_of_mem hm, smul_eq_mul]
    field_simp
  · simp [Set.indicator_of_notMem hm]

theorem integral_midTrunc {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    ∫ z, midTrunc a R z = 4 * Real.pi * Real.log (R / a) := by
  unfold midTrunc
  rw [integral_fun_norm_space (fun r => (Icc a R).indicator (fun r : ℝ => (r ^ 3)⁻¹) r)]
  have e : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 • (Icc a R).indicator (fun r : ℝ => (r ^ 3)⁻¹) r =
      (Icc a R).indicator (fun r : ℝ => r⁻¹) r := by
    intro r hr
    have hr0 : 0 < r := hr
    by_cases hm : r ∈ Icc a R
    · simp only [Set.indicator_of_mem hm, smul_eq_mul]
      field_simp
    · simp [Set.indicator_of_notMem hm]
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, show Icc a R ∩ Ioi 0 = Icc a R from
      inter_eq_left.mpr (fun r hr => lt_of_lt_of_le ha hr.1),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le haR,
    integral_inv_of_pos ha (lt_of_lt_of_le ha haR), smul_eq_mul]

section Deriv

variable {ρ : Space → ℝ} {d : ℝ}

/-- Near part, derivative on `ρ`: `x ↦ ∫ ρ(x - z) k_d(z) dz`. -/
noncomputable def nrPart (d : ℝ) (ρ : Space → ℝ) (x : Space) : Space :=
  ∫ z, ρ (x - z) • innerKernel d z

/-- Smooth part, derivative on the kernel: `x ↦ ∫ ρ(y) Φ_d(x - y) dy`. -/
noncomputable def smPart (d : ℝ) (ρ : Space → ℝ) (x : Space) : Space :=
  ∫ y, ρ y • cutKernel d (x - y)

theorem integrable_nr (hρ : Continuous ρ) (hd : 0 < d) (x : Space) :
    Integrable (fun z => ρ (x - z) • innerKernel d z) :=
  integrable_comp_smul_near hρ (measurable_innerKernel d hd) (B := 1)
    (fun z => by rw [one_mul]; exact norm_innerKernel_le hd z) x

theorem integrable_nr' (hρ : Continuous ρ) (hd : 0 < d) (x : Space) :
    Integrable (fun y => ρ y • innerKernel d (x - y)) := by
  have := (integrable_nr hρ hd x).comp_sub_left x
  refine this.congr (Filter.Eventually.of_forall (fun y => ?_))
  simp only [sub_sub_cancel]

theorem integrable_sm (hρ : Continuous ρ) (hint : Integrable ρ) (hd : 0 < d) (x : Space) :
    Integrable (fun y => ρ y • cutKernel d (x - y)) := by
  refine (hint.norm.mul_const (((d / 2) ^ 2)⁻¹)).mono' ?_ (Filter.Eventually.of_forall (fun y => ?_))
  · exact hρ.aestronglyMeasurable.smul
      ((measurable_cutKernel d hd).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_cutKernel_le hd _) (norm_nonneg _)

theorem fieldOf_eq_add (hρ : Continuous ρ) (hint : Integrable ρ) (hd : 0 < d) (x : Space) :
    fieldOf ρ x = nrPart d ρ x + smPart d ρ x := by
  unfold fieldOf nrPart smPart
  have h1 : ∫ z, ρ (x - z) • innerKernel d z = ∫ y, ρ y • innerKernel d (x - y) := by
    rw [← integral_sub_left_eq_self (fun z => ρ (x - z) • innerKernel d z) volume x]
    simp only [sub_sub_cancel]
  rw [h1, ← integral_add (integrable_nr' hρ hd x) (integrable_sm hρ hint hd x)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  simp only
  rw [← smul_add, ← coulombForce_eq_inner_add_cut]

theorem hasFDerivAt_nrPart (hρ : ContDiff ℝ 1 ρ) (hd : 0 < d) {L : ℝ}
    (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) (x : Space) :
    HasFDerivAt (nrPart d ρ)
      (∫ z, (fderiv ℝ ρ (x - z)).smulRight (innerKernel d z)) x := by
  have hρc : Continuous ρ := hρ.continuous
  have hdf : Continuous (fun y => fderiv ℝ ρ y) := hρ.continuous_fderiv one_ne_zero
  have hmk := measurable_innerKernel d hd
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hF'meas : ∀ x : Space, AEStronglyMeasurable
      (fun z => (fderiv ℝ ρ (x - z)).smulRight (innerKernel d z)) volume := by
    intro x
    exact (ContinuousLinearMap.smulRightL ℝ Space Space).aestronglyMeasurable_comp₂
      (hdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable hmk.aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun z => L * nearTrunc d z)
    (F := fun x z => ρ (x - z) • innerKernel d z)
    (F' := fun x z => (fderiv ℝ ρ (x - z)).smulRight (innerKernel d z)) (s := univ) univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall (fun x' =>
      ((hρc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).smul hmk.aestronglyMeasurable)
  · exact integrable_nr hρc hd x
  · exact hF'meas x
  · refine Filter.Eventually.of_forall (fun z x' _ => ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (hL _) (norm_innerKernel_le hd z) (norm_nonneg _) hL0
  · exact (integrable_nearTrunc d).const_mul L
  · refine Filter.Eventually.of_forall (fun z x' _ => ?_)
    have h1 : HasFDerivAt (fun x' : Space => ρ (x' - z)) (fderiv ℝ ρ (x' - z)) x' := by
      have := ((hρ.differentiable one_ne_zero) (x' - z)).hasFDerivAt.comp x'
        ((hasFDerivAt_id x').sub_const z)
      exact this.congr_fderiv (by simp)
    exact h1.smul_const (innerKernel d z)

theorem hasFDerivAt_smPart (hρ : Continuous ρ) (hint : Integrable ρ) (hd : 0 < d) (x : Space) :
    HasFDerivAt (smPart d ρ) (∫ y, ρ y • fderiv ℝ (cutKernel d) (x - y)) x := by
  have hmk := measurable_cutKernel d hd
  have hc₀ : 0 ≤ 4 + 2 * (cutLip : ℝ) := by positivity
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun y => ‖ρ y‖ * ((4 + 2 * (cutLip : ℝ)) * (((d / 2) ^ 3)⁻¹)))
    (F := fun x y => ρ y • cutKernel d (x - y))
    (F' := fun x y => ρ y • fderiv ℝ (cutKernel d) (x - y)) (s := univ) univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall (fun x' =>
      hρ.aestronglyMeasurable.smul (hmk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  · exact integrable_sm hρ hint hd x
  · exact hρ.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ (cutKernel d)).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun y x' _ => ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_fderiv_cutKernel_le hd _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc₀
    by_cases h : x' - y ∈ {w : Space | d / 2 ≤ ‖w‖}
    · rw [Set.indicator_of_mem (show ‖x' - y‖ ∈ Ici (d / 2) from h)]
      exact inv_anti₀ (by positivity) (by gcongr; exact h)
    · rw [Set.indicator_of_notMem (show ‖x' - y‖ ∉ Ici (d / 2) from h)]
      positivity
  · exact hint.norm.mul_const _
  · refine Filter.Eventually.of_forall (fun y x' _ => ?_)
    have h := (contDiff_cutKernel_aux hd (x' - y)).comp x' ((hasFDerivAt_id x').sub_const y)
    have h2 := h.const_smul (ρ y)
    exact h2.congr_fderiv (by simp)

/-- **Classical differentiability of the Newtonian field.** For `ρ ∈ C¹ ∩ L¹` with bounded gradient,
`x ↦ ∫ ρ(y) K(x-y) dy` is Fréchet differentiable at every point, with derivative
`∫ ∇ρ(x - z) ⊗ k_d(z) dz + ∫ ρ(y) DΦ_d(x - y) dy` for every `d > 0`. -/
theorem hasFDerivAt_fieldOf (hρ : ContDiff ℝ 1 ρ) (hint : Integrable ρ) (hd : 0 < d) {L : ℝ}
    (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) (x : Space) :
    HasFDerivAt (fieldOf ρ)
      ((∫ z, (fderiv ℝ ρ (x - z)).smulRight (innerKernel d z)) +
        ∫ y, ρ y • fderiv ℝ (cutKernel d) (x - y)) x := by
  have h := (hasFDerivAt_nrPart hρ hd hL x).add (hasFDerivAt_smPart hρ.continuous hint hd x)
  have hfun : fieldOf ρ = fun x' => nrPart d ρ x' + smPart d ρ x' :=
    funext (fieldOf_eq_add hρ.continuous hint hd)
  rw [hfun]
  exact h

/-- Pointwise comparison used for the middle and far zones. -/
theorem norm_smul_fderiv_cutKernel_le {d R M : ℝ} (hd : 0 < d) (hdR : d ≤ R) {x y : Space}
    {ρ : Space → ℝ} (hM : ∀ y, ‖x - y‖ ≤ R → |ρ y| ≤ M) :
    ‖ρ y • fderiv ℝ (cutKernel d) (x - y)‖ ≤
      (4 + 2 * (cutLip : ℝ)) * M * midTrunc (d / 2) R (x - y) +
        (4 + 2 * (cutLip : ℝ)) * (R ^ 3)⁻¹ * ‖ρ y‖ := by
  set c₀ : ℝ := 4 + 2 * (cutLip : ℝ) with hc₀
  have hc0 : 0 ≤ c₀ := by positivity
  have hR : 0 < R := lt_of_lt_of_le hd hdR
  have h1 := norm_fderiv_cutKernel_le hd (x - y)
  rw [norm_smul]
  have hm0 : 0 ≤ midTrunc (d / 2) R (x - y) := midTrunc_nonneg (by positivity) _ _
  by_cases hz : ‖x - y‖ ≤ R
  · have hρ := hM y hz
    have hind : (Ici (d / 2)).indicator (fun r : ℝ => (r ^ 3)⁻¹) ‖x - y‖ =
        midTrunc (d / 2) R (x - y) := by
      unfold midTrunc
      by_cases h2 : d / 2 ≤ ‖x - y‖
      · rw [Set.indicator_of_mem (show ‖x - y‖ ∈ Ici (d / 2) from h2),
          Set.indicator_of_mem (show ‖x - y‖ ∈ Icc (d / 2) R from ⟨h2, hz⟩)]
      · rw [Set.indicator_of_notMem (show ‖x - y‖ ∉ Ici (d / 2) from h2),
          Set.indicator_of_notMem (show ‖x - y‖ ∉ Icc (d / 2) R from fun h => h2 h.1)]
    rw [hind] at h1
    have hpos : 0 ≤ c₀ * (R ^ 3)⁻¹ * ‖ρ y‖ := by positivity
    calc ‖ρ y‖ * ‖fderiv ℝ (cutKernel d) (x - y)‖
        ≤ M * (c₀ * midTrunc (d / 2) R (x - y)) :=
          mul_le_mul (by simpa [Real.norm_eq_abs] using hρ) h1 (norm_nonneg _)
            ((abs_nonneg _).trans hρ)
      _ ≤ _ := by nlinarith
  · have hz' : R < ‖x - y‖ := not_le.mp hz
    have hmid : midTrunc (d / 2) R (x - y) = 0 := by
      unfold midTrunc
      exact Set.indicator_of_notMem (show ‖x - y‖ ∉ Icc (d / 2) R from fun h => hz h.2) _
    have hind : (Ici (d / 2)).indicator (fun r : ℝ => (r ^ 3)⁻¹) ‖x - y‖ ≤ (R ^ 3)⁻¹ := by
      by_cases h2 : d / 2 ≤ ‖x - y‖
      · rw [Set.indicator_of_mem (show ‖x - y‖ ∈ Ici (d / 2) from h2)]
        exact inv_anti₀ (by positivity) (by gcongr)
      · rw [Set.indicator_of_notMem (show ‖x - y‖ ∉ Ici (d / 2) from h2)]
        positivity
    rw [hmid, mul_zero, zero_add]
    calc ‖ρ y‖ * ‖fderiv ℝ (cutKernel d) (x - y)‖ ≤ ‖ρ y‖ * (c₀ * (R ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hind hc0)) (norm_nonneg _)
      _ = _ := by ring

/-- **(4.23), differentiability and bound (supporting estimate `g_field_derivative`).**
For `ρ ∈ C¹ ∩ L¹` with `‖Dρ‖ ≤ L`, for every `x`, `0 < d ≤ R` and `M` with `|ρ| ≤ M` on `B̄(x,R)`:
`‖D(K*ρ)(x)‖ ≤ 4π d L + (4 + 2 cutLip) (4π (1 + ln(R/d)) M + R⁻³ ‖ρ‖₁)`;
the field is Fréchet differentiable at `x`. -/
theorem norm_fderiv_fieldOf_le (hρ : ContDiff ℝ 1 ρ) (hint : Integrable ρ) {L : ℝ}
    (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) {x : Space} {d R M : ℝ} (hd : 0 < d) (hdR : d ≤ R)
    (hM : ∀ y, ‖x - y‖ ≤ R → |ρ y| ≤ M) :
    DifferentiableAt ℝ (fieldOf ρ) x ∧
    ‖fderiv ℝ (fieldOf ρ) x‖ ≤
      4 * Real.pi * d * L + (4 + 2 * (cutLip : ℝ)) *
        (4 * Real.pi * (1 + Real.log (R / d)) * M + (R ^ 3)⁻¹ * ∫ y, ‖ρ y‖) := by
  have hR : 0 < R := lt_of_lt_of_le hd hdR
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (by simp; exact hR.le))
  have hD := hasFDerivAt_fieldOf hρ hint hd hL x
  refine ⟨hD.differentiableAt, ?_⟩
  rw [hD.fderiv]
  set c₀ : ℝ := 4 + 2 * (cutLip : ℝ) with hc₀
  have hc0 : 0 ≤ c₀ := by positivity
  have hρc := hρ.continuous
  -- the near part
  have hnr : ‖∫ z, (fderiv ℝ ρ (x - z)).smulRight (innerKernel d z)‖ ≤ 4 * Real.pi * d * L := by
    have hb := norm_integral_le_of_norm_le ((integrable_nearTrunc d).const_mul L)
      (μ := (volume : Measure Space))
      (f := fun z => (fderiv ℝ ρ (x - z)).smulRight (innerKernel d z))
      (Filter.Eventually.of_forall (fun z => by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hL _) (norm_innerKernel_le hd z) (norm_nonneg _) hL0))
    rw [integral_const_mul, integral_nearTrunc hd] at hb
    linarith
  -- the smooth part
  have hmidint : Integrable (fun y => midTrunc (d / 2) R (x - y)) :=
    (integrable_midTrunc (half_pos hd) R).comp_sub_left x
  have hsm : ‖∫ y, ρ y • fderiv ℝ (cutKernel d) (x - y)‖ ≤
      c₀ * (4 * Real.pi * (1 + Real.log (R / d)) * M + (R ^ 3)⁻¹ * ∫ y, ‖ρ y‖) := by
    have hbint : Integrable (fun y => c₀ * M * midTrunc (d / 2) R (x - y) +
        c₀ * (R ^ 3)⁻¹ * ‖ρ y‖) :=
      (hmidint.const_mul _).add (hint.norm.const_mul _)
    have hb := norm_integral_le_of_norm_le hbint
      (μ := (volume : Measure Space))
      (f := fun y => ρ y • fderiv ℝ (cutKernel d) (x - y))
      (Filter.Eventually.of_forall (fun y => norm_smul_fderiv_cutKernel_le hd hdR hM))
    rw [integral_add (hmidint.const_mul _) (hint.norm.const_mul _), integral_const_mul,
      integral_const_mul,
      integral_sub_left_eq_self (fun z => midTrunc (d / 2) R z) volume x,
      integral_midTrunc (half_pos hd) (by linarith)] at hb
    have hlog : Real.log (R / (d / 2)) ≤ 1 + Real.log (R / d) := by
      have : R / (d / 2) = 2 * (R / d) := by field_simp
      rw [this, Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_two_lt_d9
      linarith
    have h4 : c₀ * M * (4 * Real.pi * Real.log (R / (d / 2))) ≤
        c₀ * M * (4 * Real.pi * (1 + Real.log (R / d))) := by
      gcongr
    calc _ ≤ _ := hb
      _ ≤ c₀ * M * (4 * Real.pi * (1 + Real.log (R / d))) + c₀ * (R ^ 3)⁻¹ * ∫ y, ‖ρ y‖ := by
          linarith
      _ = _ := by ring
  calc _ ≤ ‖∫ z, (fderiv ℝ ρ (x - z)).smulRight (innerKernel d z)‖ +
        ‖∫ y, ρ y • fderiv ℝ (cutKernel d) (x - y)‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end Deriv

/-- The field in Glassey's normalisation `E = (4π)⁻¹ K * ρ`. -/
noncomputable def glasseyField (ρ : Space → ℝ) (x : Space) : Space := (4 * Real.pi)⁻¹ • fieldOf ρ x

/-- **(4.23) for `E = (4π)⁻¹ K * ρ`** (supporting estimate `g_field_derivative`), absolute constant `c`:
for `ρ ∈ C¹ ∩ L¹`, `‖Dρ‖ ≤ L` (Lip ρ), `|ρ| ≤ M` on `B̄(x,R)`, `0 < d ≤ R`:
`E` is differentiable at `x` and
`‖DE(x)‖ ≤ c ((1 + ln(R/d)) M + d L + R⁻³ ‖ρ‖₁)`.  No sign hypothesis on `ρ` is needed. -/
theorem field_derivative_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (ρ : Space → ℝ), ContDiff ℝ 1 ρ → Integrable ρ → ∀ L : ℝ,
      (∀ y, ‖fderiv ℝ ρ y‖ ≤ L) → ∀ (x : Space) (d R M : ℝ), 0 < d → d ≤ R →
      (∀ y, ‖x - y‖ ≤ R → |ρ y| ≤ M) →
      DifferentiableAt ℝ (glasseyField ρ) x ∧
      ‖fderiv ℝ (glasseyField ρ) x‖ ≤
        c * ((1 + Real.log (R / d)) * M + d * L + (R ^ 3)⁻¹ * ∫ y, ‖ρ y‖) := by
  set c₀ : ℝ := 4 + 2 * (cutLip : ℝ) with hc₀
  have hc0 : 0 ≤ c₀ := by positivity
  refine ⟨(4 * Real.pi)⁻¹ * (4 * Real.pi + c₀ * (4 * Real.pi) + c₀), by positivity, ?_⟩
  intro ρ hρ hint L hL x d R M hd hdR hM
  obtain ⟨hdiff, hb⟩ := norm_fderiv_fieldOf_le hρ hint hL hd hdR hM
  have hR : 0 < R := lt_of_lt_of_le hd hdR
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (by simp; exact hR.le))
  have hlog : 0 ≤ Real.log (R / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hI0 : 0 ≤ ∫ y, ‖ρ y‖ := integral_nonneg (fun y => norm_nonneg _)
  refine ⟨hdiff.const_smul ((4 * Real.pi)⁻¹), ?_⟩
  have hfd : fderiv ℝ (glasseyField ρ) x = (4 * Real.pi)⁻¹ • fderiv ℝ (fieldOf ρ) x := by
    unfold glasseyField
    exact fderiv_const_smul hdiff ((4 * Real.pi)⁻¹)
  rw [hfd, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpi := Real.pi_pos
  set A := (1 + Real.log (R / d)) * M with hA
  have hA0 : 0 ≤ A := by positivity
  set B := d * L with hB
  have hB0 : 0 ≤ B := by positivity
  set C := (R ^ 3)⁻¹ * ∫ y, ‖ρ y‖ with hC
  have hC0 : 0 ≤ C := by positivity
  have h1 : 4 * Real.pi * d * L + c₀ * (4 * Real.pi * (1 + Real.log (R / d)) * M + C) =
      4 * Real.pi * B + c₀ * (4 * Real.pi) * A + c₀ * C := by rw [hA, hB]; ring
  rw [h1] at hb
  calc (4 * Real.pi)⁻¹ * ‖fderiv ℝ (fieldOf ρ) x‖
      ≤ (4 * Real.pi)⁻¹ * (4 * Real.pi * B + c₀ * (4 * Real.pi) * A + c₀ * C) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (4 * Real.pi)⁻¹ * ((4 * Real.pi + c₀ * (4 * Real.pi) + c₀) * (A + B + C)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (4 * Real.pi)⁻¹)
        have : 0 ≤ 4 * Real.pi := by positivity
        nlinarith [mul_nonneg this hB0, mul_nonneg (mul_nonneg hc0 this) hA0, mul_nonneg hc0 hC0,
          mul_nonneg this hA0, mul_nonneg this hC0, mul_nonneg (mul_nonneg hc0 this) hB0,
          mul_nonneg (mul_nonneg hc0 this) hC0, mul_nonneg hc0 hA0, mul_nonneg hc0 hB0]
    _ = _ := by rw [hA, hB, hC]; ring

/-- **(4.25), corollary** (supporting estimate `g_field_derivative`): with `‖ρ‖_∞ ≤ c₂`, `‖ρ‖₁ ≤ c₁`,
`‖Dρ‖ ≤ L`, one has `‖D_xE‖ ≤ c (c₂ + c₁ + 1)(1 + ln* L)` with `c` absolute
(Glassey's `c_T (1 + ln*(sup |D_xρ|))`, `c_T` depending only on `c₁, c₂`, linearly).
Here `ln*` is `lnStar`; the constant is `c * (c₂ + c₁ + 1)`. -/
theorem field_derivative_log_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (ρ : Space → ℝ), ContDiff ℝ 1 ρ → Integrable ρ → ∀ L c₁ c₂ : ℝ,
      (∀ y, ‖fderiv ℝ ρ y‖ ≤ L) → (∀ y, |ρ y| ≤ c₂) → (∫ y, ‖ρ y‖) ≤ c₁ → ∀ x : Space,
      DifferentiableAt ℝ (glasseyField ρ) x ∧
      ‖fderiv ℝ (glasseyField ρ) x‖ ≤ c * (c₂ + c₁ + 1) * (1 + lnStar L) := by
  obtain ⟨c, hc, hmain⟩ := field_derivative_bound
  refine ⟨c * 2, by positivity, ?_⟩
  intro ρ hρ hint L c₁ c₂ hL hρb hρ1 x
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hc₂ : 0 ≤ c₂ := (abs_nonneg _).trans (hρb 0)
  have hI0 : 0 ≤ ∫ y, ‖ρ y‖ := integral_nonneg (fun y => norm_nonneg _)
  have hc₁ : 0 ≤ c₁ := hI0.trans hρ1
  set L' : ℝ := max L 1 with hL'
  have hL'1 : 1 ≤ L' := le_max_right _ _
  have hL'pos : 0 < L' := by linarith
  have hdR : L'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL'1
  obtain ⟨hd, hb⟩ := hmain ρ hρ hint L hL x L'⁻¹ 1 c₂ (inv_pos.mpr hL'pos) hdR
    (fun y _ => hρb y)
  refine ⟨hd, hb.trans ?_⟩
  have hlog : Real.log (1 / L'⁻¹) = Real.log L' := by simp
  rw [hlog]
  have h1 : 1 + Real.log L' ≤ 1 + lnStar L := by
    by_cases hL1 : 1 ≤ L
    · rw [lnStar_of_one_le hL1, show L' = L from max_eq_left hL1]
      linarith
    · have : L' = 1 := max_eq_right (not_le.mp hL1).le
      rw [this, Real.log_one]
      have := lnStar_nonneg hL0
      linarith
  have hlog0 : 0 ≤ Real.log L' := Real.log_nonneg hL'1
  have hdL : L'⁻¹ * L ≤ 1 := by
    rw [inv_mul_le_iff₀ hL'pos, mul_one]; exact le_max_left L 1
  have hln : 0 ≤ lnStar L := lnStar_nonneg hL0
  have e : ((1:ℝ) ^ 3)⁻¹ = 1 := by norm_num
  rw [e, one_mul]
  have hI := hρ1
  have hmul : (1 + Real.log L') * c₂ ≤ (1 + lnStar L) * c₂ := by gcongr
  nlinarith [mul_nonneg hc.le hc₂, mul_nonneg hc.le hc₁, mul_nonneg hc.le hln,
    mul_nonneg (mul_nonneg hc.le hc₂) hln, mul_nonneg (mul_nonneg hc.le hc₁) hln]

end TerminalFieldCoulomb.Glassey.Analytic
