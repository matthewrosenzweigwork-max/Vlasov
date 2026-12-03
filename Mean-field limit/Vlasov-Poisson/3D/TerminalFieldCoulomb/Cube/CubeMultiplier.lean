import Mathlib
import TerminalFieldCoulomb.Banuelos.Thm72Class
import TerminalFieldCoulomb.Banuelos.KernelRegularity
import TerminalFieldCoulomb.Cube.NewtonFourier
import TerminalFieldCoulomb.Cube.NewtonOriginFinal
import TerminalFieldCoulomb.Potential.Integrability

/-!
# `cube_multiplier` (manuscript the corresponding source passage)

Source: "For every `p ≥ 2`, `‖(∂_jK^ℓ)*g‖_p ≤ C p ‖g‖_p`".  This file builds the radial mollifier
used to regularise `K`, and the test-function operator `dKconv`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace Convolution
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

/-- A concrete smooth radial probability density supported in the closed unit ball. -/
theorem exists_radialMollifier : ∃ φ : Space → ℝ, IsRadialMollifier φ := by
  set s : Space → ℝ := fun x => expNegInvGlue (1 - ‖x‖ ^ 2) with hs
  have hsm : ContDiff ℝ ∞ s :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hs0 : ∀ x, 0 ≤ s x := fun x => expNegInvGlue.nonneg _
  have hsupp : Function.support s = ball (0 : Space) 1 := by
    ext x
    simp only [Function.mem_support, hs, mem_ball_zero_iff]
    constructor
    · intro h
      by_contra h1
      apply h
      apply expNegInvGlue.zero_of_nonpos
      nlinarith [norm_nonneg x]
    · intro h
      have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      exact (expNegInvGlue.pos_of_pos this).ne'
  have hts : tsupport s ⊆ closedBall (0 : Space) 1 :=
    closure_minimal (hsupp ▸ ball_subset_closedBall) isClosed_closedBall
  have hcs : HasCompactSupport s :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (hsupp ▸ ball_subset_closedBall)
  have hint : Integrable s := hsm.continuous.integrable_of_hasCompactSupport hcs
  have hpos : 0 < ∫ x, s x := by
    rw [integral_pos_iff_support_of_nonneg hs0 hint, hsupp]
    exact Metric.measure_ball_pos _ _ one_pos
  refine ⟨fun x => (∫ x, s x)⁻¹ * s x, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact contDiff_const.mul hsm
  · intro x y hxy
    simp only [hs]; rw [hxy]
  · intro x; exact mul_nonneg (inv_nonneg.2 hpos.le) (hs0 x)
  · rw [integral_const_mul]; field_simp
  · exact (tsupport_mul_subset_right).trans hts

/-! ### Reflected test functions and integration by parts -/

theorem contDiff_reflect {g : Space → ℝ} (hg : ContDiff ℝ 1 g) (x : Space) :
    ContDiff ℝ 1 (fun y => g (x - y)) :=
  hg.comp (contDiff_const.sub contDiff_id)

theorem hasCompactSupport_reflect {g : Space → ℝ} (hc : HasCompactSupport g) (x : Space) :
    HasCompactSupport (fun y => g (x - y)) :=
  hc.comp_homeomorph (Homeomorph.subLeft x)

theorem hasLineDerivAt_reflect {g : Space → ℝ} (hg : ContDiff ℝ 1 g) (x y v : Space) :
    HasLineDerivAt ℝ (fun y => g (x - y)) (-(fderiv ℝ g (x - y) v)) y v := by
  have h1 : HasFDerivAt (fun y : Space => x - y) (-(ContinuousLinearMap.id ℝ Space)) y :=
    (hasFDerivAt_id y).const_sub x
  have h2 := ((hg.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y h1
  have h3 := h2.hasLineDerivAt v
  have e : (fderiv ℝ g (x - y) ∘SL (-ContinuousLinearMap.id ℝ Space)) v =
      -(fderiv ℝ g (x - y) v) := by simp
  rw [e] at h3
  exact h3

/-- Integration by parts: `∫ k_{v,w}(y) g(x-y) dy = ∫ K_w(y) (∂_v g)(x-y) dy`. -/
theorem integral_kvw_mul_reflect {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η)
    (v w x : Space) {g : Space → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ y, kvw φ η v w y * g (x - y) = ∫ y, Kw φ η w y * fderiv ℝ g (x - y) v := by
  have hχc := hasCompactSupport_reflect hc x
  have hχ := contDiff_reflect hg x
  have hKw := (contDiff_Kw hφ hη w)
  have hkv := continuous_kvw hφ hη v w
  have hKwc : Continuous (Kw φ η w) := hKw.continuous
  have hdg : Continuous (fun y => fderiv ℝ g (x - y) v) :=
    ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const
  have hdgc : HasCompactSupport (fun y => fderiv ℝ g (x - y) v) := by
    have : HasCompactSupport (fun y => fderiv ℝ g (x - y)) :=
      (hc.fderiv (𝕜 := ℝ)).comp_homeomorph (Homeomorph.subLeft x)
    exact this.comp_left (g := fun L : Space →L[ℝ] ℝ => L v) (by simp)
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Space)) (B := ContinuousLinearMap.mul ℝ ℝ) (f := Kw φ η w)
    (f' := kvw φ η v w) (g := fun y => g (x - y)) (g' := fun y => -(fderiv ℝ g (x - y) v)) (v := v)
    (by exact (hkv.mul hχ.continuous).integrable_of_hasCompactSupport hχc.mul_left)
    (by exact (hKwc.mul hdg.neg).integrable_of_hasCompactSupport hdgc.neg.mul_left)
    (by exact (hKwc.mul hχ.continuous).integrable_of_hasCompactSupport hχc.mul_left)
    (fun y _ => by
      have := ((hKw.differentiable (by simp)) y).hasFDerivAt.hasLineDerivAt v
      exact this)
    (fun y _ => hasLineDerivAt_reflect hg x y v)
  simp only [ContinuousLinearMap.mul_apply', integral_neg, mul_neg] at key
  exact neg_inj.mp key.symm

/-! ### The limit `η ↓ 0` -/

theorem abs_Kw_le_two {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η)
    (w y : Space) (hy : y ≠ 0) : |Kw φ η w y| ≤ 2 * ‖w‖ * ‖coulombForce y‖ := by
  have hK : kernelSmooth φ η y = coulombForce y - kernelLocal φ η y := by
    unfold kernelLocal; abel
  have h1 : ‖kernelSmooth φ η y‖ ≤ 2 * ‖coulombForce y‖ := by
    rw [hK]
    refine (norm_sub_le _ _).trans ?_
    have := hφ.norm_kernelLocal_le hη hy
    rw [← norm_coulombForce] at this
    linarith
  have h2 : |Kw φ η w y| ≤ ‖w‖ * ‖kernelSmooth φ η y‖ := by
    have : Kw φ η w y = ⟪w, kernelSmooth φ η y⟫ := rfl
    rw [this]; exact abs_real_inner_le_norm _ _
  calc |Kw φ η w y| ≤ ‖w‖ * ‖kernelSmooth φ η y‖ := h2
    _ ≤ ‖w‖ * (2 * ‖coulombForce y‖) := by gcongr
    _ = 2 * ‖w‖ * ‖coulombForce y‖ := by ring

theorem Kw_eq_Kc {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η) (w y : Space)
    (hy : η < ‖y‖) : Kw φ η w y = Kc w y := by
  unfold Kw Kc
  rw [hφ.kernelSmooth_eq_of_gt hη hy]
  rfl

theorem tendsto_integral_Kw_reflect {φ : Space → ℝ} (hφ : IsRadialMollifier φ) (w x : Space)
    {h : Space → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) {η : ℕ → ℝ}
    (hpos : ∀ m, 0 < η m) (ht : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun m => ∫ y, Kw φ (η m) w y * h (x - y)) atTop
      (𝓝 (∫ y, Kc w y * h (x - y))) := by
  have hcx : Continuous fun y => h (x - y) := hh.comp (continuous_const.sub continuous_id)
  have hcc := hasCompactSupport_reflect hc x
  have hint : Integrable (fun y => h (x - y) • coulombForce y) :=
    locallyIntegrable_coulombForce.integrable_smul_left_of_hasCompactSupport hcx hcc
  have h0 : ∀ᵐ y : Space ∂volume, y ≠ 0 := by
    simp [ae_iff]
  refine tendsto_integral_of_dominated_convergence
    (fun y => 2 * ‖w‖ * ‖h (x - y) • coulombForce y‖) (fun m => ?_) (hint.norm.const_mul _)
    (fun m => ?_) ?_
  · exact ((contDiff_Kw hφ (hpos m) w).continuous.mul hcx).aestronglyMeasurable
  · filter_upwards [h0] with y hy
    rw [norm_mul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
    calc |Kw φ (η m) w y| * |h (x - y)| ≤ (2 * ‖w‖ * ‖coulombForce y‖) * |h (x - y)| := by
          gcongr; exact abs_Kw_le_two hφ (hpos m) w y hy
      _ = _ := by ring
  · filter_upwards [h0] with y hy
    have hev : ∀ᶠ m in atTop, η m < ‖y‖ := ht.eventually (eventually_lt_nhds (norm_pos_iff.2 hy))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with m hm
    rw [Kw_eq_Kc hφ (hpos m) w y hm]

/-! ### Instantiating Bañuelos Thm 7.2 on the regularised kernels -/

theorem differentiable_kvw {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {η : ℝ} (hη : 0 < η)
    (v w : Space) : Differentiable ℝ (kvw φ η v w) := by
  have hks := hφ.contDiff_kernelSmooth hη
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (kernelSmooth φ η)) := hks.fderiv_right (m := ∞) (by simp)
  have h2 : ContDiff ℝ ∞ (fun x => innerSL ℝ w (fderiv ℝ (kernelSmooth φ η) x v)) :=
    (innerSL ℝ w).contDiff.comp (h1.clm_apply contDiff_const)
  have : kvw φ η v w = fun x => innerSL ℝ w (fderiv ℝ (kernelSmooth φ η) x v) :=
    funext fun x => kvw_eq hφ hη v w x
  rw [this]
  exact h2.differentiable (by simp)

/-- **Class bound for the regularised kernels, uniform in `η`.**  There is `C` such that for all
`η > 0`, all `v, w` of norm `≤ 1`, all `p ≥ 2` and all `f ∈ L¹ ∩ L^p`,
`‖k_{v,w} ⋆ f‖_p ≤ C (p-1) ‖f‖_p`. -/
theorem kvw_class_bound {φ : Space → ℝ} (hφ : IsRadialMollifier φ) :
    ∃ C : ℝ, ∀ η : ℝ, 0 < η → ∀ v w : Space, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → ∀ p : ℝ, 2 ≤ p →
      ∀ f : Space → ℝ, MemLp f 1 volume → MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (kvw φ η v w ⋆[ContinuousLinearMap.mul ℝ ℝ] f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * (p - 1)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C0, hC0, hgr⟩ := norm_fderiv_kvw_le hφ
  obtain ⟨C, hC⟩ := Banuelos.banuelos_thm_7_2_class 3 (by norm_num) (max (4 * Real.pi) C0)
  refine ⟨C, fun η hη v w hv hw p hp f hf1 hfp => ?_⟩
  have hk := memLp_kvw hφ hη v w
  have hK : MemLp (kvw φ η v w) 2 volume := by simpa using hk.re
  obtain ⟨hk', -, hbd⟩ := multiplier_bound hφ hη v w
  have hvw : ‖v‖ * ‖w‖ ≤ 1 := by nlinarith [norm_nonneg v, norm_nonneg w]
  refine hC (kvw φ η v w) hK ?_ (fun X _ => (differentiable_kvw hφ hη v w) X) ?_ p hp f hf1 hfp
  · filter_upwards [hbd] with ξ h
    refine h.trans ((mul_le_mul_of_nonneg_left hvw (by positivity)).trans ?_)
    rw [mul_one]; exact le_max_left _ _
  · refine (Banuelos.fderiv_bound_iff_gradient_bound (kvw φ η v w)
      (fun X => max (4 * Real.pi) C0 * (‖X‖ ^ (3 + 1))⁻¹)).1 (fun X hX => ?_)
    have h1 := hgr η hη v w X
    have hX' : 0 < ‖X‖ := norm_pos_iff.2 hX
    have h2 : ((max ‖X‖ η) ^ 4)⁻¹ ≤ (‖X‖ ^ 4)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hX'.le (le_max_left _ _) 4)
    have h3 : C0 * ‖v‖ * ‖w‖ ≤ C0 := by
      calc C0 * ‖v‖ * ‖w‖ = C0 * (‖v‖ * ‖w‖) := by ring
        _ ≤ C0 * 1 := mul_le_mul_of_nonneg_left hvw hC0
        _ = C0 := mul_one _
    calc ‖fderiv ℝ (kvw φ η v w) X‖ ≤ C0 * ‖v‖ * ‖w‖ * ((max ‖X‖ η) ^ 4)⁻¹ := h1
      _ ≤ C0 * (‖X‖ ^ 4)⁻¹ := by gcongr
      _ ≤ max (4 * Real.pi) C0 * (‖X‖ ^ (3 + 1))⁻¹ := by
          gcongr; exact le_max_right _ _

/-! ### The operator `(∂_jK^ℓ) * ·` on test functions, and its `L^p` bound -/

/-- **The operator `g ↦ (∂_jK^ℓ) * g` on test functions `g ∈ C¹_c(ℝ³)`.**
`∂_jK^ℓ` is the distributional derivative of the `L¹_loc` function `K^ℓ = ⟨e_ℓ, K⟩`
(`K = coulombForce`), so `((∂_jK^ℓ) * g)(x) = ⟨∂_jK^ℓ, g(x - ·)⟩ = -∫ K^ℓ(y) ∂_{y_j}[g(x-y)] dy
= ∫ K^ℓ(y) (∂_j g)(x-y) dy`.  By `dKconv_eq_pv_add_origin` this equals
`p.v. ∫ ∂_jK^ℓ(y) g(x-y) dy + (4π/3) δ_{jℓ} g(x)`: the principal value plus the term supported at
the origin (manuscript the corresponding source passage, the corresponding source passage). -/
noncomputable def dKconv (j ℓ : Fin 3) (g : Space → ℝ) (x : Space) : ℝ :=
  ∫ y, Kc (EuclideanSpace.single ℓ 1) y * fderiv ℝ g (x - y) (EuclideanSpace.single j 1)

/-- `(∂_jK^ℓ) * g = p.v. + (4π/3) δ_{jℓ} g`: the limit of the truncated integrals over `{|y| > ε}`
equals `dKconv - (4π/3) δ_{jℓ} g(x)`. -/
theorem dKconv_eq_pv_add_origin (j ℓ : Fin 3) {g : Space → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (x : Space) :
    Tendsto (fun ε : ℝ => ∫ y in {y : Space | ε < ‖y‖},
        fderiv ℝ (Kc (EuclideanSpace.single ℓ 1)) y (EuclideanSpace.single j 1) * g (x - y))
      (𝓝[>] (0 : ℝ))
      (𝓝 (dKconv j ℓ g x - (4 * Real.pi / 3) * (if j = ℓ then 1 else 0) * g x)) := by
  have h := newton_pv_origin_components (contDiff_reflect hg x) (hasCompactSupport_reflect hc x) j ℓ
  have hd : ∀ y, fderiv ℝ (fun y => g (x - y)) y (EuclideanSpace.single j 1) =
      -(fderiv ℝ g (x - y) (EuclideanSpace.single j 1)) := fun y => by
    have h1 := (((contDiff_reflect hg x).differentiable one_ne_zero) y).hasFDerivAt.hasLineDerivAt
      (EuclideanSpace.single j (1 : ℝ))
    exact h1.unique (hasLineDerivAt_reflect hg x y _)
  simp only [hd, mul_neg, integral_neg, sub_zero] at h
  unfold dKconv
  convert h using 2
  ring

theorem tendsto_conv_kvw {φ : Space → ℝ} (hφ : IsRadialMollifier φ) (j ℓ : Fin 3) {g : Space → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : Space) {η : ℕ → ℝ}
    (hpos : ∀ m, 0 < η m) (ht : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun m => (kvw φ (η m) (EuclideanSpace.single j 1) (EuclideanSpace.single ℓ 1)
      ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x) atTop (𝓝 (dKconv j ℓ g x)) := by
  have hdg : Continuous (fun z => fderiv ℝ g z (EuclideanSpace.single j 1)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdgc : HasCompactSupport (fun z => fderiv ℝ g z (EuclideanSpace.single j 1)) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
      (by simp)
  have := tendsto_integral_Kw_reflect hφ (EuclideanSpace.single ℓ 1) x hdg hdgc hpos ht
  refine this.congr (fun m => ?_)
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  exact (integral_kvw_mul_reflect hφ (hpos m) _ _ x hg hc).symm

/-- **`cube_multiplier` on test functions (manuscript the corresponding source passage).**  There is an absolute constant `C`
such that for all `j, ℓ ∈ {0,1,2}`, all `p ≥ 2` and all `g ∈ C¹_c(ℝ³)`,
`‖(∂_jK^ℓ) * g‖_p ≤ C p ‖g‖_p` (here `(∂_jK^ℓ) * g = dKconv j ℓ g`, p.v. plus origin term). -/
theorem cube_multiplier_test : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ℓ : Fin 3, ∀ p : ℝ, 2 ≤ p →
    ∀ g : Space → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm (dKconv j ℓ g) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * p) * eLpNorm g (ENNReal.ofReal p) volume := by
  obtain ⟨φ, hφ⟩ := exists_radialMollifier
  obtain ⟨C, hC⟩ := kvw_class_bound hφ
  refine ⟨max C 0, le_max_right _ _, fun j ℓ p hp g hg hc => ?_⟩
  set η : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hη
  have hpos : ∀ m, 0 < η m := fun m => by simp only [hη]; positivity
  have ht : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set F : ℕ → Space → ℝ := fun m => kvw φ (η m) (EuclideanSpace.single j 1)
    (EuclideanSpace.single ℓ 1) ⋆[ContinuousLinearMap.mul ℝ ℝ] g with hF
  have hFc : ∀ m, Continuous (F m) := fun m =>
    hc.continuous_convolution_right _ (continuous_kvw hφ (hpos m) _ _).locallyIntegrable
      hg.continuous
  have hg1 : MemLp g 1 volume := hg.continuous.memLp_of_hasCompactSupport hc
  have hgp : MemLp g (ENNReal.ofReal p) volume := hg.continuous.memLp_of_hasCompactSupport hc
  have hbd : ∀ m, eLpNorm (F m) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * (p - 1)) * eLpNorm g (ENNReal.ofReal p) volume := fun m =>
    hC (η m) (hpos m) _ _ (by simp) (by simp) p hp g hg1 hgp
  have hlim : ∀ x, Tendsto (fun m => F m x) atTop (𝓝 (dKconv j ℓ g x)) := fun x =>
    tendsto_conv_kvw hφ j ℓ hg hc x hpos ht
  have hmeas : AEStronglyMeasurable (dKconv j ℓ g) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m => (hFc m).aestronglyMeasurable)
      (Eventually.of_forall hlim)
  have h1 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
    (fun m => (hFc m).aestronglyMeasurable) _ hmeas (Eventually.of_forall hlim)
  refine h1.trans ((liminf_le_of_frequently_le' (Eventually.of_forall hbd).frequently).trans ?_)
  have hp0 : 0 ≤ p - 1 := by linarith
  have hm0 : 0 ≤ max C 0 := le_max_right _ _
  have hle : ENNReal.ofReal (C * (p - 1)) ≤ ENNReal.ofReal (max C 0 * p) :=
    ENNReal.ofReal_le_ofReal (calc
      C * (p - 1) ≤ max C 0 * (p - 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
      _ ≤ max C 0 * p := mul_le_mul_of_nonneg_left (by linarith) hm0)
  exact mul_le_mul_left hle _

end TerminalFieldCoulomb.Cube
