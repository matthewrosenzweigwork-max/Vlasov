import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.Integrability
import TerminalFieldCoulomb.Potential.NewtonFormula
import TerminalFieldCoulomb.Potential.Gradient
import TerminalFieldCoulomb.Potential.KernelSplit

/-! `prep_kernel_split`, ζ-regularized clause (the manuscript, last two sentences):
for `0 < ζ < a`, the smooth local potential `g * ψ_ζ - g * ψ_a` lies between `0` and `g`,
its force `K_ζ - K_a` obeys `|·| ≤ ‖x‖⁻² 1_{‖x‖<a}`, and both agree with `g_L`, `K_L` for
`‖x‖ > ζ`. -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

/-- `‖Kv‖ ≤ ‖x‖⁻²` from the directional bound. -/
theorem norm_le_of_abs_inner_le {Kv x : Space}
    (h : ∀ w, |⟪Kv, w⟫| ≤ |⟪coulombForce x, w⟫|) : ‖Kv‖ ≤ (‖x‖ ^ 2)⁻¹ := by
  have h1 := h Kv
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at h1
  have h2 : |⟪coulombForce x, Kv⟫| ≤ ‖coulombForce x‖ * ‖Kv‖ := abs_real_inner_le_norm _ _
  rw [norm_coulombForce] at h2
  by_cases h0 : ‖Kv‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖Kv‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

namespace IsRadialMollifier

variable {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ)
include hψ

theorem integrable_self : Integrable ψ := by
  refine hψ.smooth.continuous.integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 1)
    (fun y hy => hψ.tsupport_subset (subset_tsupport _ hy))

/-- Newton's formula in the unscaled variable. -/
theorem potentialSmooth_eq_unscaled {c : ℝ} (hc : 0 < c) (x : Space) :
    potentialSmooth ψ c x = ∫ u, ψ u * (max ‖x‖ (c * ‖u‖))⁻¹ := by
  rw [hψ.newton_formula hc x]
  have h := Measure.integral_comp_smul (μ := (volume : Measure Space))
    (fun y => mollScale ψ c y * (max ‖x‖ ‖y‖)⁻¹) c
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [h3, abs_of_pos (by positivity : 0 < (c ^ 3)⁻¹)] at h
  have e : ∀ u : Space, mollScale ψ c (c • u) * (max ‖x‖ ‖c • u‖)⁻¹ =
      (c ^ 3)⁻¹ * (ψ u * (max ‖x‖ (c * ‖u‖))⁻¹) := by
    intro u
    simp [mollScale, smul_smul, hc.ne', norm_smul, abs_of_pos hc]
    ring
  simp_rw [e] at h
  rw [integral_const_mul, smul_eq_mul] at h
  have := mul_left_cancel₀ (inv_ne_zero (by positivity : c ^ 3 ≠ 0)) h
  exact this.symm

theorem integrable_unscaled (c : ℝ) {x : Space} (hx : x ≠ 0) :
    Integrable (fun u : Space => ψ u * (max ‖x‖ (c * ‖u‖))⁻¹) := by
  have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ((hψ.integrable_self).mul_const ‖x‖⁻¹).mono' ?_ (Filter.Eventually.of_forall (fun u => ?_))
  · exact (hψ.smooth.continuous.measurable.mul
      (by fun_prop : Measurable fun u : Space => (max ‖x‖ (c * ‖u‖))⁻¹)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (hψ.nonneg u), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hs (le_max_left _ _)) (hψ.nonneg u)

theorem potentialSmooth_anti_scale {ζ a : ℝ} (hζ : 0 < ζ) (hζa : ζ ≤ a) {x : Space} (hx : x ≠ 0) :
    potentialSmooth ψ a x ≤ potentialSmooth ψ ζ x := by
  have ha : 0 < a := hζ.trans_le hζa
  have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hψ.potentialSmooth_eq_unscaled ha, hψ.potentialSmooth_eq_unscaled hζ]
  refine integral_mono (hψ.integrable_unscaled a hx) (hψ.integrable_unscaled ζ hx)
    (fun u => ?_)
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (lt_max_of_lt_left hs) ?_) (hψ.nonneg u)
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_right hζa (norm_nonneg u))

theorem contDiff_potentialSmooth {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (potentialSmooth ψ c) := by
  have hloc : LocallyIntegrable (fun t : Space => ‖t‖⁻¹) := by
    simpa using locallyIntegrable_inv_pow (k := 1) (by norm_num) (0 : Space)
  have h := (hψ.hasCompactSupport_mollScale hc).contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) (n := ⊤) (hψ.contDiff_mollScale c) hloc
  have e : potentialSmooth ψ c = convolution (mollScale ψ c) (fun t : Space => ‖t‖⁻¹)
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext y
    simp [convolution, potentialSmooth]
  rw [e]
  exact h

/-- **`prep_kernel_split`, ζ-regularized clause.** For `0 < ζ < a`, with `G = g * ψ_ζ - g * ψ_a`
(smooth) and force `K_ζ - K_a = -∇G`:
`0 ≤ G ≤ g`, `‖K_ζ - K_a‖ ≤ ‖x‖⁻² 1_{‖x‖<a}` (for `x ≠ 0`), and `G = g_L`, `K_ζ - K_a = K_L` for
`‖x‖ > ζ`. -/
theorem zeta_regularized {ζ a : ℝ} (hζ : 0 < ζ) (hζa : ζ < a) :
    ContDiff ℝ ∞ (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) ∧
    (∀ x : Space, x ≠ 0 →
      0 ≤ potentialSmooth ψ ζ x - potentialSmooth ψ a x ∧
      potentialSmooth ψ ζ x - potentialSmooth ψ a x ≤ coulombPotential x) ∧
    (∀ x : Space, x ≠ 0 →
      HasFDerivAt (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x)
        (-(innerSL ℝ (kernelSmooth ψ ζ x - kernelSmooth ψ a x))) x ∧
      ‖kernelSmooth ψ ζ x - kernelSmooth ψ a x‖ ≤ if ‖x‖ < a then (‖x‖ ^ 2)⁻¹ else 0) ∧
    (∀ x : Space, ζ < ‖x‖ →
      potentialSmooth ψ ζ x - potentialSmooth ψ a x = potentialLocal ψ a x ∧
      kernelSmooth ψ ζ x - kernelSmooth ψ a x = kernelLocal ψ a x) := by
  have ha : 0 < a := hζ.trans hζa
  refine ⟨(hψ.contDiff_potentialSmooth hζ).sub (hψ.contDiff_potentialSmooth ha),
    fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · linarith [hψ.potentialSmooth_anti_scale hζ hζa.le hx]
  · have h0 : 0 ≤ potentialSmooth ψ a x := by
      rw [hψ.newton_formula ha x]
      exact integral_nonneg (fun y => mul_nonneg (hψ.mollScale_nonneg ha y) (by positivity))
    have hg : coulombPotential x = ‖x‖⁻¹ := rfl
    linarith [hψ.potentialSmooth_le hζ hx]
  · have h := (hψ.hasFDerivAt_potentialSmooth hζ x).sub (hψ.hasFDerivAt_potentialSmooth ha x)
    refine h.congr_fderiv ?_
    rw [map_sub]
    abel
  · have hF : HasFDerivAt (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x)
        (-(innerSL ℝ (kernelSmooth ψ ζ x - kernelSmooth ψ a x))) x := by
      have h := (hψ.hasFDerivAt_potentialSmooth hζ x).sub (hψ.hasFDerivAt_potentialSmooth ha x)
      refine h.congr_fderiv ?_
      rw [map_sub]
      abel
    by_cases hxa : ‖x‖ < a
    · simp only [hxa, ↓reduceIte]
      refine norm_le_of_abs_inner_le (fun w => ?_)
      refine abs_inner_le_of_radial_lipschitz hx hF ?_ w
      intro B hB
      have hxs : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hBs : 0 < ‖B‖ := norm_pos_iff.mpr hB
      have e : ∀ c : ℝ, 0 < c → ∀ z : Space,
          potentialSmooth ψ c z = ∫ y, mollScale ψ c y * (max ‖z‖ ‖y‖)⁻¹ :=
        fun c hc z => hψ.newton_formula hc z
      unfold coulombPotential
      simp only [e ζ hζ, e a ha]
      rcases le_total ‖x‖ ‖B‖ with hle | hle
      · have h1 := hψ.maxInv_integral_sub hζ hxs hle
        have h2 := hψ.maxInv_integral_sub ha hxs hle
        have h3 : ‖B‖⁻¹ ≤ ‖x‖⁻¹ := inv_anti₀ hxs hle
        have hE : |‖B‖⁻¹ - ‖x‖⁻¹| = ‖x‖⁻¹ - ‖B‖⁻¹ := by
          rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
        rw [hE, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · have h1 := hψ.maxInv_integral_sub hζ hBs hle
        have h2 := hψ.maxInv_integral_sub ha hBs hle
        have h3 : ‖x‖⁻¹ ≤ ‖B‖⁻¹ := inv_anti₀ hBs hle
        have hE : |‖B‖⁻¹ - ‖x‖⁻¹| = ‖B‖⁻¹ - ‖x‖⁻¹ := abs_of_nonneg (by linarith)
        rw [hE, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · simp only [hxa, ↓reduceIte]
      have hxa' : a ≤ ‖x‖ := not_lt.mp hxa
      have h1 := hψ.kernelLocal_eq_zero_of_ge ha hxa'
      unfold kernelLocal at h1
      rw [hψ.kernelSmooth_eq_of_gt hζ (hζa.trans_le hxa')]
      rw [h1, norm_zero]
  · unfold potentialLocal
    rw [hψ.potentialSmooth_eq_of_gt hζ hx]
    rfl
  · unfold kernelLocal
    rw [hψ.kernelSmooth_eq_of_gt hζ hx]

end IsRadialMollifier

/-- The radial probability mass `𝔪` of `ψ`: the law of `‖u‖` under the density `ψ(u) du`. -/
noncomputable def massMeasure (ψ : Space → ℝ) : Measure ℝ :=
  (volume.withDensity fun u : Space => ENNReal.ofReal (ψ u)).map (fun u : Space => ‖u‖)

namespace IsRadialMollifier

variable {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ)
include hψ

theorem isProbabilityMeasure_massMeasure : IsProbabilityMeasure (massMeasure ψ) := by
  refine ⟨?_⟩
  unfold massMeasure
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hψ.integrable_self
      (Filter.Eventually.of_forall hψ.nonneg), hψ.integral_eq_one]
  simp

theorem massMeasure_Icc_eq_one : massMeasure ψ (Icc 0 1) = 1 := by
  have := hψ.isProbabilityMeasure_massMeasure
  have hmeas : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
  rw [← prob_compl_eq_zero_iff hmeas]
  unfold massMeasure
  have hS : MeasurableSet {u : Space | ‖u‖ ∈ (Icc (0 : ℝ) 1)ᶜ} :=
    (measurable_norm hmeas.compl)
  rw [Measure.map_apply (by fun_prop) hmeas.compl]
  rw [show (fun u : Space => ‖u‖) ⁻¹' (Icc (0 : ℝ) 1)ᶜ = {u : Space | ‖u‖ ∈ (Icc (0 : ℝ) 1)ᶜ} from rfl,
    withDensity_apply _ hS]
  have hz : ∀ u ∈ {u : Space | ‖u‖ ∈ (Icc (0 : ℝ) 1)ᶜ}, ENNReal.ofReal (ψ u) = (0 : ℝ≥0∞) := by
    intro u hu
    have hu' : 1 < ‖u‖ := by
      simp only [mem_ofPred_eq, mem_compl_iff, mem_Icc, not_and, not_le] at hu
      exact hu (norm_nonneg u)
    have : ψ u = 0 := by
      by_contra h
      have := hψ.tsupport_subset (subset_tsupport _ h)
      rw [mem_closedBall_zero_iff] at this
      linarith
    simp [this]
  rw [setLIntegral_congr_fun hS hz]
  simp

/-- **Newton's formula in the form of the source (manuscript the corresponding source passage)**:
`g * ψ_a (x) = ∫ (‖x‖ ∨ a u)⁻¹ d𝔪(u)` with `𝔪` the radial probability mass of `ψ`. -/
theorem newton_formula_mass {a : ℝ} (ha : 0 < a) (x : Space) :
    potentialSmooth ψ a x = ∫ s, (max ‖x‖ (a * s))⁻¹ ∂(massMeasure ψ) := by
  rw [hψ.potentialSmooth_eq_unscaled ha x]
  unfold massMeasure
  rw [integral_map (by fun_prop) (by fun_prop : Measurable fun s : ℝ => (max ‖x‖ (a * s))⁻¹).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      (hψ.smooth.continuous.measurable.ennreal_ofReal.aemeasurable)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  simp [ENNReal.toReal_ofReal (hψ.nonneg u)]

end IsRadialMollifier

end TerminalFieldCoulomb.Potential
