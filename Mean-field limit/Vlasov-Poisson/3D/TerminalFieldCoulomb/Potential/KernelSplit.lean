import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.Integrability
import TerminalFieldCoulomb.Potential.FieldSupBound
import TerminalFieldCoulomb.Potential.NewtonFormula
import TerminalFieldCoulomb.Potential.IBP
import TerminalFieldCoulomb.Potential.Gradient

/-! `prep_kernel_split` (the manuscript), first part: `g_L ≥ 0` and
`|K_L| ≤ ‖x‖⁻² 1_{‖x‖<a}`, and `K_a = K` outside `B_a`. -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

theorem hasFDerivAt_coulombPotential {x : Space} (hx : x ≠ 0) :
    HasFDerivAt coulombPotential (-(innerSL ℝ (coulombForce x))) x := by
  have hn : 0 < ‖(0 : Space) - x‖ ^ 2 + 0 ^ 2 := by
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp; positivity
  have h := hasFDerivAt_softPot 0 (ε := 0) x hn
  have hfun : softPot 0 0 = coulombPotential := by
    funext y
    simp [softPot, coulombPotential, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun] at h
  refine h.congr_fderiv ?_
  ext v
  have : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp [coulombForce, Real.sqrt_sq (norm_nonneg _), inv_pow]

theorem max_inv_pointwise {s s' r : ℝ} (hs : 0 < s) (hss' : s ≤ s') :
    0 ≤ (max s r)⁻¹ - (max s' r)⁻¹ ∧ (max s r)⁻¹ - (max s' r)⁻¹ ≤ s⁻¹ - s'⁻¹ := by
  have hs' : 0 < s' := hs.trans_le hss'
  have hss : s'⁻¹ ≤ s⁻¹ := inv_anti₀ hs hss'
  rcases le_total r s with h1 | h1
  · rw [max_eq_left h1, max_eq_left (h1.trans hss')]
    exact ⟨by linarith, le_refl _⟩
  · rw [max_eq_right h1]
    rcases le_total r s' with h2 | h2
    · rw [max_eq_left h2]
      have : s'⁻¹ ≤ r⁻¹ := inv_anti₀ (hs.trans_le h1) h2
      have h3 : r⁻¹ ≤ s⁻¹ := inv_anti₀ hs h1
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_right h2]
      exact ⟨by linarith, by linarith⟩

theorem innerSL_injective' {u w : Space} (h : innerSL ℝ u = innerSL ℝ w) : u = w := by
  have h2 := congrArg (fun L : Space →L[ℝ] ℝ => L (u - w)) h
  simp only [innerSL_apply_apply, inner_sub_right] at h2
  have h3 : ⟪u - w, u - w⟫ = 0 := by
    have h4 := real_inner_comm w u
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h3)

theorem continuousAt_coulombForce {x : Space} (hx : x ≠ 0) : ContinuousAt coulombForce x := by
  unfold coulombForce
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  exact ContinuousAt.smul (ContinuousAt.inv₀ (continuousAt_id.norm.pow 3) (by simpa using pow_ne_zero 3 this))
    continuousAt_id

theorem abs_deriv_le_of_abs_sub_le {φ ψ : ℝ → ℝ} {φ' ψ' : ℝ} (hφ : HasDerivAt φ φ' 0)
    (hψ : HasDerivAt ψ ψ' 0) (h : ∀ᶠ t in 𝓝 (0 : ℝ), |φ t - φ 0| ≤ |ψ t - ψ 0|) :
    |φ'| ≤ |ψ'| := by
  have h1 := hφ.tendsto_slope_zero_right.abs
  have h2 := hψ.tendsto_slope_zero_right.abs
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
  have ht' : 0 < t := ht0
  simp only [smul_eq_mul, zero_add, abs_mul, abs_inv, abs_of_pos ht']
  exact mul_le_mul_of_nonneg_left ht (by positivity)

/-- Directional estimate from a radial `1/r`-Lipschitz bound: if `F` has gradient `-Kv` at `x ≠ 0`
and `|F(B) - F(x)| ≤ |‖B‖⁻¹ - ‖x‖⁻¹|` for all `B ≠ 0`, then `|⟪Kv, w⟫| ≤ |⟪K(x), w⟫|`. -/
theorem abs_inner_le_of_radial_lipschitz {F : Space → ℝ} {Kv : Space} {x : Space} (hx : x ≠ 0)
    (hF : HasFDerivAt F (-(innerSL ℝ Kv)) x)
    (hlip : ∀ B : Space, B ≠ 0 →
      |F B - F x| ≤ |coulombPotential B - coulombPotential x|) (w : Space) :
    |⟪Kv, w⟫| ≤ |⟪coulombForce x, w⟫| := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • w) w t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  have hline0 : x + (0 : ℝ) • w = x := by simp
  have hφ : HasDerivAt (fun t : ℝ => F (x + t • w)) (-⟪Kv, w⟫) 0 := by
    have h := hF
    rw [← hline0] at h
    have := h.comp_hasDerivAt (0 : ℝ) (hline 0)
    simpa [Function.comp_def, innerSL_apply_apply, hline0] using this
  have hψ' : HasDerivAt (fun t : ℝ => coulombPotential (x + t • w)) (-⟪coulombForce x, w⟫) 0 := by
    have h := hasFDerivAt_coulombPotential hx
    rw [← hline0] at h
    have := h.comp_hasDerivAt (0 : ℝ) (hline 0)
    simpa [Function.comp_def, innerSL_apply_apply, hline0] using this
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      |F (x + t • w) - F (x + (0 : ℝ) • w)|
      ≤ |coulombPotential (x + t • w) - coulombPotential (x + (0 : ℝ) • w)| := by
    have hc : Continuous (fun t : ℝ => x + t • w) := by fun_prop
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • w ≠ 0 := by
      have : {t : ℝ | x + t • w ≠ 0} ∈ 𝓝 (0 : ℝ) :=
        (isOpen_ne_fun hc continuous_const).mem_nhds (by simpa using hx)
      exact this
    filter_upwards [hne] with t ht
    rw [hline0]
    exact hlip _ ht
  have := abs_deriv_le_of_abs_sub_le hφ hψ' hev
  simpa using this

namespace IsRadialMollifier

variable {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ)
include hψ

/-- Outside the support, `g * ψ_a = g`. -/
theorem potentialSmooth_eq_of_gt {a : ℝ} (ha : 0 < a) {x : Space} (hx : a < ‖x‖) :
    potentialSmooth ψ a x = ‖x‖⁻¹ := by
  rw [hψ.newton_formula ha x]
  have : ∀ y, mollScale ψ a y * (max ‖x‖ ‖y‖)⁻¹ = mollScale ψ a y * ‖x‖⁻¹ := by
    intro y
    by_cases h : mollScale ψ a y = 0
    · simp [h]
    · have := hψ.norm_le_of_mollScale_ne_zero ha h
      rw [max_eq_left (by linarith)]
  simp_rw [this]
  rw [integral_mul_const, hψ.integral_mollScale ha, one_mul]

/-- Outside the support, `K_a = K`. -/
theorem kernelSmooth_eq_of_gt {a : ℝ} (ha : 0 < a) {x : Space} (hx : a < ‖x‖) :
    kernelSmooth ψ a x = coulombForce x := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (ha.trans hx)
  have h1 := hψ.hasFDerivAt_potentialSmooth ha x
  have h2 := hasFDerivAt_coulombPotential hx0
  have hev : potentialSmooth ψ a =ᶠ[𝓝 x] coulombPotential := by
    have : {z : Space | a < ‖z‖} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hx
    filter_upwards [this] with z hz
    exact hψ.potentialSmooth_eq_of_gt ha hz
  have h3 := h1.congr_of_eventuallyEq hev.symm
  have h4 := h2.unique h3
  exact (innerSL_injective' (neg_injective h4)).symm

theorem integrable_mollScale_mul_maxInv {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    Integrable (fun y : Space => mollScale ψ a y * (max s ‖y‖)⁻¹) := by
  refine ((hψ.integrable_mollScale ha).mul_const s⁻¹).mono' (by
    have := (hψ.continuous_mollScale a).measurable
    exact (this.mul (by fun_prop : Measurable fun y : Space => (max s ‖y‖)⁻¹)).aestronglyMeasurable) (Filter.Eventually.of_forall (fun y => ?_))
  have h0 := hψ.mollScale_nonneg ha y
  rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hs (le_max_left _ _)) h0

/-- `s ↦ ∫ ψ_a(y) / max(s, ‖y‖) dy` is nonincreasing and `s⁻¹ - ·` is nondecreasing. -/
theorem maxInv_integral_sub {a : ℝ} (ha : 0 < a) {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s') :
    0 ≤ (∫ y, mollScale ψ a y * (max s ‖y‖)⁻¹) - ∫ y, mollScale ψ a y * (max s' ‖y‖)⁻¹ ∧
      (∫ y, mollScale ψ a y * (max s ‖y‖)⁻¹) - ∫ y, mollScale ψ a y * (max s' ‖y‖)⁻¹ ≤
        s⁻¹ - s'⁻¹ := by
  have hs' : 0 < s' := hs.trans_le hss'
  rw [← integral_sub (hψ.integrable_mollScale_mul_maxInv ha hs)
    (hψ.integrable_mollScale_mul_maxInv ha hs')]
  have hI : ∫ y, mollScale ψ a y * (s⁻¹ - s'⁻¹) = s⁻¹ - s'⁻¹ := by
    rw [integral_mul_const, hψ.integral_mollScale ha, one_mul]
  constructor
  · refine integral_nonneg (fun y => ?_)
    simp only [Pi.zero_apply]
    rw [← mul_sub]
    exact mul_nonneg (hψ.mollScale_nonneg ha y) (max_inv_pointwise (r := ‖y‖) hs hss').1
  · rw [← hI]
    refine integral_mono ((hψ.integrable_mollScale_mul_maxInv ha hs).sub
      (hψ.integrable_mollScale_mul_maxInv ha hs')) ((hψ.integrable_mollScale ha).mul_const _)
      (fun y => ?_)
    simp only
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (max_inv_pointwise (r := ‖y‖) hs hss').2
      (hψ.mollScale_nonneg ha y)

theorem potentialSmooth_le {a : ℝ} (ha : 0 < a) {x : Space} (hx : x ≠ 0) :
    potentialSmooth ψ a x ≤ ‖x‖⁻¹ := by
  have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hψ.newton_formula ha x]
  calc ∫ y, mollScale ψ a y * (max ‖x‖ ‖y‖)⁻¹ ≤ ∫ y, mollScale ψ a y * ‖x‖⁻¹ :=
        integral_mono (hψ.integrable_mollScale_mul_maxInv ha hs)
          ((hψ.integrable_mollScale ha).mul_const _)
          (fun y => mul_le_mul_of_nonneg_left (inv_anti₀ hs (le_max_left _ _))
            (hψ.mollScale_nonneg ha y))
    _ = ‖x‖⁻¹ := by rw [integral_mul_const, hψ.integral_mollScale ha, one_mul]

/-- **`prep_kernel_split`, clause `g_L ≥ 0`.** -/
theorem potentialLocal_nonneg {a : ℝ} (ha : 0 < a) {x : Space} (hx : x ≠ 0) :
    0 ≤ potentialLocal ψ a x := by
  unfold potentialLocal coulombPotential
  linarith [hψ.potentialSmooth_le ha hx]

/-- `g_L` is nonincreasing in the radius, with a `1/r` Lipschitz estimate. -/
theorem potentialLocal_antitone {a : ℝ} (ha : 0 < a) {x x' : Space} (hx : x ≠ 0)
    (hxx' : ‖x‖ ≤ ‖x'‖) :
    0 ≤ potentialLocal ψ a x - potentialLocal ψ a x' ∧
      potentialLocal ψ a x - potentialLocal ψ a x' ≤ ‖x‖⁻¹ - ‖x'‖⁻¹ := by
  have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := hψ.maxInv_integral_sub ha hs hxx'
  have e : ∀ z : Space, potentialSmooth ψ a z = ∫ y, mollScale ψ a y * (max ‖z‖ ‖y‖)⁻¹ :=
    fun z => hψ.newton_formula ha z
  unfold potentialLocal coulombPotential
  rw [e x, e x']
  constructor <;> linarith [h.1, h.2]

/-- `g_L → ∞` at the origin (manuscript the corresponding source passage). -/
theorem tendsto_potentialLocal_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (potentialLocal ψ a) (𝓝[≠] 0) atTop := by
  set A : ℝ := ∫ y, (‖(0 : Space) - y‖ ^ 1)⁻¹ * mollScale ψ a y with hA
  have hint : Integrable (fun y : Space => (‖(0 : Space) - y‖ ^ 1)⁻¹ * mollScale ψ a y) :=
    integrable_inv_pow_mul (k := 1) (by norm_num) (hψ.continuous_mollScale a)
      (hψ.hasCompactSupport_mollScale ha) 0
  have hbound : ∀ x : Space, x ≠ 0 → potentialSmooth ψ a x ≤ A := by
    intro x hx
    have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [hψ.newton_formula ha x]
    refine integral_mono_ae (hψ.integrable_mollScale_mul_maxInv ha hs) hint ?_
    filter_upwards [ae_ne_point (0 : Space)] with y hy
    simp only [zero_sub, norm_neg, pow_one]
    rw [mul_comm]
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hyn (le_max_right _ _)) (hψ.mollScale_nonneg ha y)
  have h1 : Tendsto (fun x : Space => ‖x‖⁻¹) (𝓝[≠] 0) atTop := by
    have h0 : Tendsto (fun x : Space => ‖x‖) (𝓝[≠] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (continuous_norm.tendsto (0 : Space)).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set Space)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact norm_pos_iff.mpr hx
    exact tendsto_inv_nhdsGT_zero.comp h0
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-A) h1)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have := hbound x hx
  show ‖x‖⁻¹ + -A ≤ ‖x‖⁻¹ - potentialSmooth ψ a x
  linarith

theorem hasFDerivAt_potentialLocal {a : ℝ} (ha : 0 < a) {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (potentialLocal ψ a) (-(innerSL ℝ (kernelLocal ψ a x))) x := by
  have h := (hasFDerivAt_coulombPotential hx).sub (hψ.hasFDerivAt_potentialSmooth ha x)
  refine h.congr_fderiv ?_
  unfold kernelLocal
  rw [map_sub]
  abel

/-- Directional form of the `K_L` estimate: `|⟪K_L(x), w⟫| ≤ |⟪K(x), w⟫|`. -/
theorem abs_inner_kernelLocal_le {a : ℝ} (ha : 0 < a) {x : Space} (hx : x ≠ 0) (w : Space) :
    |⟪kernelLocal ψ a x, w⟫| ≤ |⟪coulombForce x, w⟫| := by
  refine abs_inner_le_of_radial_lipschitz hx (hψ.hasFDerivAt_potentialLocal ha hx) ?_ w
  intro B hB
  unfold coulombPotential
  rcases le_total ‖x‖ ‖B‖ with hle | hle
  · have h := (hψ.potentialLocal_antitone ha hx hle)
    have h3 : ‖B‖⁻¹ ≤ ‖x‖⁻¹ := inv_anti₀ (norm_pos_iff.mpr hx) hle
    rw [abs_sub_comm, abs_of_nonneg h.1, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h.2
  · have h := (hψ.potentialLocal_antitone ha hB hle)
    have h3 : ‖x‖⁻¹ ≤ ‖B‖⁻¹ := inv_anti₀ (norm_pos_iff.mpr hB) hle
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact h.2

/-- **`prep_kernel_split`, clause `|K_L| ≤ ‖x‖⁻²`** (valid for every `x ≠ 0`). -/
theorem norm_kernelLocal_le {a : ℝ} (ha : 0 < a) {x : Space} (hx : x ≠ 0) :
    ‖kernelLocal ψ a x‖ ≤ (‖x‖ ^ 2)⁻¹ := by
  have h := hψ.abs_inner_kernelLocal_le ha hx (kernelLocal ψ a x)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at h
  have h2 : |⟪coulombForce x, kernelLocal ψ a x⟫| ≤ ‖coulombForce x‖ * ‖kernelLocal ψ a x‖ :=
    abs_real_inner_le_norm _ _
  rw [norm_coulombForce] at h2
  by_cases h0 : ‖kernelLocal ψ a x‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖kernelLocal ψ a x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem contDiff_kernelSmooth {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (kernelSmooth ψ a) := by
  have h := (hψ.hasCompactSupport_mollScale ha).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (n := ⊤) (hψ.contDiff_mollScale a) locallyIntegrable_coulombForce
  have e : kernelSmooth ψ a = convolution (mollScale ψ a) coulombForce
      (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext x
    simp [convolution, kernelSmooth]
  rw [e]
  exact h

/-- `K_L = 0` on the sphere `‖x‖ = a` (by continuity from outside). -/
theorem kernelLocal_eq_zero_of_ge {a : ℝ} (ha : 0 < a) {x : Space} (hx : a ≤ ‖x‖) :
    kernelLocal ψ a x = 0 := by
  rcases hx.lt_or_eq with h | h
  · unfold kernelLocal
    rw [hψ.kernelSmooth_eq_of_gt ha h, sub_self]
  · have hx0 : x ≠ 0 := norm_pos_iff.mp (h ▸ ha)
    have hc : ContinuousAt (kernelLocal ψ a) x := by
      unfold kernelLocal
      exact (continuousAt_coulombForce hx0).sub (hψ.contDiff_kernelSmooth ha).continuous.continuousAt
    have h1 : Tendsto (fun t : ℝ => kernelLocal ψ a (t • x)) (𝓝[>] 1) (𝓝 (kernelLocal ψ a x)) := by
      have : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
        have hcont : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
        have := hcont.tendsto 1
        rw [one_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact hc.tendsto.comp this
    have h2 : Tendsto (fun t : ℝ => kernelLocal ψ a (t • x)) (𝓝[>] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (1 : ℝ) < t := ht
      have : a < ‖t • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), ← h]
        nlinarith [norm_pos_iff.mpr hx0]
      unfold kernelLocal
      rw [hψ.kernelSmooth_eq_of_gt ha this, sub_self]
    exact tendsto_nhds_unique h1 h2

/-- **`prep_kernel_split`, clause `|K_L(x)| ≤ ‖x‖⁻² 1_{‖x‖<a}`**, for `x ≠ 0`. -/
theorem norm_kernelLocal_le_indicator {a : ℝ} (ha : 0 < a) {x : Space} (hx : x ≠ 0) :
    ‖kernelLocal ψ a x‖ ≤ if ‖x‖ < a then (‖x‖ ^ 2)⁻¹ else 0 := by
  by_cases h : ‖x‖ < a
  · simp only [h, ↓reduceIte]; exact hψ.norm_kernelLocal_le ha hx
  · simp only [h, ↓reduceIte, hψ.kernelLocal_eq_zero_of_ge ha (not_lt.mp h), norm_zero, le_refl]

end IsRadialMollifier

end TerminalFieldCoulomb.Potential
