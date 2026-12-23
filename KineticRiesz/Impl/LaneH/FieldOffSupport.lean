module

public import KineticRiesz.Frozen.Shared.rieszPotential
public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import KineticRiesz.Frozen.Shared.spatialDensity

/-!
# G4a physical part: the field of a separated component (l.7739-7745)

`∇ g_s = -K_s` off the origin, and for a component whose spatial density is supported in
`closedBall y₀ a`, at `x` with `a < |x - y₀|` the field `-g_s * ∇ρ` equals `K_s * ρ`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Filter Topology
open scoped ContDiff Convolution

theorem hasFDerivAt_rieszPotential {d : ℕ} (s : ℝ) {y : Pos d} (hy : y ≠ 0) :
    HasFDerivAt (rieszPotential s) (-(innerSL ℝ (rieszForce s y))) y := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hsq : HasFDerivAt (fun z : Pos d => ‖z‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hu : 0 < ‖y‖ ^ 2 := by positivity
  by_cases hs : s = 0
  · subst hs
    have hlog := ((Real.hasDerivAt_log hu.ne').comp_hasFDerivAt y hsq).const_mul (-(1 / 2 : ℝ))
    have heq : (fun z : Pos d => -(1 / 2 : ℝ) * (Real.log ∘ fun z : Pos d => ‖z‖ ^ 2) z) =
        rieszPotential 0 := by
      funext z; simp only [Function.comp_apply, rieszPotential, ite_true, Real.log_pow]; push_cast
      ring
    rw [← heq]
    convert hlog using 1
    ext v
    simp only [rieszForce, neg_apply, innerSL_apply_apply, inner_smul_left,
      smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, RCLike.conj_to_real, zero_add,
      Real.rpow_two]
    field_simp
  · have hrp := ((Real.hasDerivAt_rpow_const (p := -s / 2) (Or.inl hu.ne')).comp_hasFDerivAt y
      hsq).const_mul (1 / s)
    have heq : (fun z : Pos d => 1 / s * ((fun u : ℝ => u ^ (-s / 2)) ∘ fun z : Pos d => ‖z‖ ^ 2) z) =
        rieszPotential s := by
      funext z
      simp only [Function.comp_apply, rieszPotential, hs, ite_false]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z), one_div_mul_eq_div]
      congr 2; push_cast; ring
    rw [← heq]
    convert hrp using 1
    ext v
    have hpow : (‖y‖ ^ 2) ^ (-s / 2 - 1) = (‖y‖ ^ (s + 2))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_neg hn.le]
      congr 1; push_cast; ring
    simp only [rieszForce, neg_apply, innerSL_apply_apply, inner_smul_left,
      smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, RCLike.conj_to_real, hpow]
    field_simp

theorem continuousAt_rieszForce {d : ℕ} (s : ℝ) {y : Pos d} (hy : y ≠ 0) :
    ContinuousAt (rieszForce s) y := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  unfold rieszForce
  exact ((continuous_norm.continuousAt.rpow_const (Or.inl hn.ne')).inv₀
    (Real.rpow_pos_of_pos hn _).ne').smul continuousAt_id

theorem fderiv_rieszPotential_apply {d : ℕ} (s : ℝ) {y : Pos d} (hy : y ≠ 0) (v : Pos d) :
    fderiv ℝ (rieszPotential s) y v = -inner ℝ (rieszForce s y) v := by
  rw [(hasFDerivAt_rieszPotential s hy).fderiv]; rfl

/-- off-support integration by parts: for `ρ ∈ C¹` with `tsupport ρ ⊆ closedBall y₀ a` and
`a < |x - y₀|`, `-∫ g_s(y) ∇ρ(x - y) dy = ∫ ρ(x - y) K_s(y) dy`. Every real `s`. -/
theorem neg_integral_potential_smul_gradient_eq {d : ℕ} (s : ℝ) {ρ : Pos d → ℝ}
    (hρ : ContDiff ℝ 1 ρ) {y₀ : Pos d} {a : ℝ} (hsupp : tsupport ρ ⊆ Metric.closedBall y₀ a)
    {x : Pos d} (hx : a < ‖x - y₀‖) :
    -∫ y, rieszPotential s y • gradient ρ (x - y) = ∫ y, ρ (x - y) • rieszForce s y := by
  set K : Set (Pos d) := Metric.closedBall (x - y₀) a with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  have hK0 : ∀ y ∈ K, y ≠ 0 := by
    intro y hy h0
    rw [h0, hKdef, Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at hy
    linarith
  have hout : ∀ y, y ∉ K → x - y ∉ tsupport ρ := by
    intro y hy hm
    apply hy
    have := hsupp hm
    rw [Metric.mem_closedBall, dist_eq_norm] at this ⊢
    rw [show y - (x - y₀) = -(x - y - y₀) by abel, norm_neg]; exact this
  have hρ0 : ∀ y, y ∉ K → ρ (x - y) = 0 := fun y hy => image_eq_zero_of_notMem_tsupport (hout y hy)
  have hdρ0 : ∀ y, y ∉ K → fderiv ℝ ρ (x - y) = 0 := fun y hy => by
    by_contra h
    exact hout y hy (support_fderiv_subset ℝ (Function.mem_support.2 h))
  have hρc : Continuous ρ := hρ.continuous
  have hdρc : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by norm_num)
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hgc : ContinuousOn (rieszPotential s) K := fun y hy =>
    (hasFDerivAt_rieszPotential s (hK0 y hy)).continuousAt.continuousWithinAt
  have hKc : ContinuousOn (rieszForce s) K := fun y hy =>
    (continuousAt_rieszForce s (hK0 y hy)).continuousWithinAt
  have hint : ∀ F : Pos d → ℝ, ContinuousOn F K → (∀ y, y ∉ K → F y = 0) → Integrable F :=
    fun F hF h0 => (hF.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero h0
  have hintV : ∀ F : Pos d → Pos d, ContinuousOn F K → (∀ y, y ∉ K → F y = 0) → Integrable F :=
    fun F hF h0 => (hF.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero h0
  set h : Pos d → ℝ := fun y => ρ (x - y) with hh
  have hhd : ∀ y, HasFDerivAt h (-(fderiv ℝ ρ (x - y))) y := by
    intro y
    have := (hρd (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    simpa [hh, Function.comp_def] using this
  have hhsupp : tsupport h ⊆ K := closure_minimal (fun y hy => by
    by_contra hk; exact hy (hρ0 y hk)) Metric.isClosed_closedBall
  have hcomp : Continuous fun y : Pos d => x - y := continuous_const.sub continuous_id
  have hLint : Integrable fun y => rieszPotential s y • gradient ρ (x - y) :=
    hintV _ (hgc.smul ((InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.comp
      (hdρc.comp hcomp)).continuousOn) fun y hy => by
        simp [gradient, hdρ0 y hy]
  have hRint : Integrable fun y => ρ (x - y) • rieszForce s y :=
    hintV _ ((hρc.comp hcomp).continuousOn.smul hKc) fun y hy => by simp [hρ0 y hy]
  refine ext_inner_left ℝ fun v => ?_
  rw [inner_neg_right, ← integral_inner hLint, ← integral_inner hRint]
  have hL : ∀ y, inner ℝ v (rieszPotential s y • gradient ρ (x - y)) =
      -(rieszPotential s y * fderiv ℝ h y v) := by
    intro y
    rw [(hhd y).fderiv, inner_smul_right, real_inner_comm, gradient,
      InnerProductSpace.toDual_symm_apply]
    simp
  have hR : ∀ y, inner ℝ v (ρ (x - y) • rieszForce s y) =
      -(fderiv ℝ (rieszPotential s) y v * h y) := by
    intro y
    by_cases hy : y ∈ K
    · rw [fderiv_rieszPotential_apply s (hK0 y hy), inner_smul_right, real_inner_comm]
      simp [hh]; ring
    · simp [hh, hρ0 y hy]
  simp_rw [hL, hR, integral_neg, neg_neg]
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · refine (hint (fun y => -inner ℝ (rieszForce s y) v * h y)
      (((hKc.inner continuousOn_const).neg).mul (hρc.comp hcomp).continuousOn)
      (fun y hy => by simp [hh, hρ0 y hy])).congr (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ K
    · simp only; rw [fderiv_rieszPotential_apply s (hK0 y hy)]
    · simp [hh, hρ0 y hy]
  · refine (hint (fun y => rieszPotential s y * -(fderiv ℝ ρ (x - y) v))
      (hgc.mul (((hdρc.comp hcomp).clm_apply continuous_const).neg.continuousOn))
      (fun y hy => by simp [hdρ0 y hy])).congr (Eventually.of_forall fun y => ?_)
    simp [(hhd y).fderiv]
  · exact hint _ (hgc.mul (hρc.comp hcomp).continuousOn) (fun y hy => by simp [hh, hρ0 y hy])
  · exact fun y hy => (hasFDerivAt_rieszPotential s (hK0 y (hhsupp hy))).differentiableAt
  · exact fun y _ => (hhd y).differentiableAt

theorem norm_rieszForce {d : ℕ} (s : ℝ) {y : Pos d} (hy : y ≠ 0) :
    ‖rieszForce s y‖ = ‖y‖ ^ (-(s + 1)) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  unfold rieszForce
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), ← Real.rpow_neg hn.le]
  conv_lhs => rhs; rw [← Real.rpow_one ‖y‖]
  rw [← Real.rpow_add hn]; congr 1; ring

/-- the force kernel truncated to `δ ≤ |y|` (proof device for the off-support derivative bounds) -/
noncomputable def truncForce {d : ℕ} (s δ : ℝ) (y : Pos d) : Pos d := by
  classical exact if δ ≤ ‖y‖ then rieszForce s y else 0

theorem norm_truncForce_le {d : ℕ} {s δ : ℝ} (hs : -1 ≤ s) (hδ : 0 < δ) (y : Pos d) :
    ‖truncForce s δ y‖ ≤ δ ^ (-(s + 1)) := by
  unfold truncForce
  split_ifs with h
  · rw [norm_rieszForce s (norm_pos_iff.1 (hδ.trans_le h))]
    exact Real.rpow_le_rpow_of_nonpos hδ h (by linarith)
  · simp only [norm_zero]; positivity

theorem measurable_rieszForce {d : ℕ} (s : ℝ) : Measurable (rieszForce (d := d) s) := by
  unfold rieszForce
  exact ((measurable_norm.pow_const (s + 2)).inv).smul measurable_id

theorem measurable_truncForce {d : ℕ} (s δ : ℝ) : Measurable (truncForce (d := d) s δ) := by
  unfold truncForce
  exact Measurable.ite (measurableSet_le measurable_const measurable_norm) (measurable_rieszForce s)
    measurable_const

theorem locallyIntegrable_truncForce {d : ℕ} {s δ : ℝ} (hs : -1 ≤ s) (hδ : 0 < δ) :
    LocallyIntegrable (truncForce (d := d) s δ) := by
  refine (locallyIntegrable_const (δ ^ (-(s + 1)))).mono
    (measurable_truncForce s δ).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]; exact norm_truncForce_le hs hδ y

theorem hasCompactSupport_comp_sub {d : ℕ} {E' : Type} [NormedAddCommGroup E'] {g : Pos d → E'}
    (hcg : HasCompactSupport g) (x : Pos d) : HasCompactSupport fun t => g (x - t) := by
  refine HasCompactSupport.intro (hcg.isCompact.image (continuous_sub_left x))
    fun t ht => ?_
  refine image_eq_zero_of_notMem_tsupport fun hm => ht ⟨x - t, hm, by simp⟩

theorem norm_conv_truncForce_le {E' F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {d : ℕ} {s δ : ℝ} (hs : -1 ≤ s) (hδ : 0 < δ)
    (L : Pos d →L[ℝ] F' →L[ℝ] E') {g : Pos d → F'} (hg : Continuous g)
    (hcg : HasCompactSupport g) (x : Pos d) :
    ‖(truncForce s δ ⋆[L, volume] g) x‖ ≤ ‖L‖ * δ ^ (-(s + 1)) * ∫ y, ‖g y‖ := by
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by rw [Measure.neg]; exact hneg.map_eq⟩
  have hgi : Integrable fun t => ‖g (x - t)‖ :=
    (hg.comp (continuous_const.sub continuous_id)).norm.integrable_of_hasCompactSupport
      (hasCompactSupport_comp_sub hcg x).norm
  rw [convolution_def]
  calc ‖∫ t, L (truncForce s δ t) (g (x - t))‖
      ≤ ∫ t, ‖L‖ * δ ^ (-(s + 1)) * ‖g (x - t)‖ := by
        refine norm_integral_le_of_norm_le (hgi.const_mul _) (Eventually.of_forall fun t => ?_)
        refine (L.le_opNorm₂ _ _).trans ?_
        gcongr
        exact norm_truncForce_le hs hδ t
    _ = ‖L‖ * δ ^ (-(s + 1)) * ∫ t, ‖g (x - t)‖ := integral_const_mul _ _
    _ = ‖L‖ * δ ^ (-(s + 1)) * ∫ y, ‖g y‖ := by
        rw [integral_sub_left_eq_self (fun y => ‖g y‖) volume x]

theorem norm_iteratedFDeriv_conv_truncForce_le {d : ℕ} {s δ : ℝ} (hs : -1 ≤ s) (hδ : 0 < δ)
    (j : ℕ) :
    ∀ {E' F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup E']
      [NormedSpace ℝ E'] [CompleteSpace E'] (L : Pos d →L[ℝ] F' →L[ℝ] E') {g : Pos d → F'},
      ContDiff ℝ j g → HasCompactSupport g → ∀ x,
      ‖iteratedFDeriv ℝ j (truncForce s δ ⋆[L, volume] g) x‖ ≤
        ‖L‖ * δ ^ (-(s + 1)) * ∫ y, ‖iteratedFDeriv ℝ j g y‖ := by
  induction j with
  | zero =>
    intro E' F' _ _ _ _ _ L g hg hcg x
    simp only [norm_iteratedFDeriv_zero]
    exact norm_conv_truncForce_le hs hδ L hg.continuous hcg x
  | succ j ih =>
    intro E' F' _ _ _ _ _ L g hg hcg x
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.le_add_left 1 j)
    have hK := locallyIntegrable_truncForce (d := d) hs hδ
    have hfd : fderiv ℝ (truncForce s δ ⋆[L, volume] g) =
        truncForce s δ ⋆[L.precompR (Pos d), volume] fderiv ℝ g :=
      funext fun x₀ => (hcg.hasFDerivAt_convolution_right L hK hg1 x₀).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hfd]
    have hgd : ContDiff ℝ j (fderiv ℝ g) := hg.fderiv_right (by exact_mod_cast le_refl _)
    have key := ih (L.precompR (Pos d)) hgd (hcg.fderiv (𝕜 := ℝ)) x
    simp only [norm_iteratedFDeriv_fderiv] at key
    have hI0 : 0 ≤ ∫ y, ‖iteratedFDeriv ℝ (j + 1) g y‖ := integral_nonneg fun y => norm_nonneg _
    refine key.trans ?_
    gcongr
    exact ContinuousLinearMap.norm_precompR_le _ L

/-- off-support form of the frozen field: on `a + δ ≤ |x - y₀|` the field `-g_s * ∇ρ` is the
convolution of `ρ` with the truncated kernel -/
theorem rieszFieldSmooth_eq_conv_truncForce {d : ℕ} (s : ℝ) {f : Phase d → ℝ}
    (hρ : ContDiff ℝ 1 (spatialDensity f)) {y₀ : Pos d} {a δ : ℝ} (hδ : 0 < δ)
    (hsupp : tsupport (spatialDensity f) ⊆ Metric.closedBall y₀ a) {x : Pos d}
    (hx : a + δ ≤ ‖x - y₀‖) :
    rieszFieldSmooth s f x =
      (truncForce s δ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] spatialDensity f) x := by
  unfold rieszFieldSmooth
  rw [neg_integral_potential_smul_gradient_eq s hρ hsupp (by linarith), convolution_def]
  congr 1; funext t
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
  by_cases h0 : spatialDensity f (x - t) = 0
  · simp [h0]
  · have hm := hsupp (subset_tsupport _ (Function.mem_support.2 h0))
    rw [Metric.mem_closedBall, dist_eq_norm] at hm
    have ht : δ ≤ ‖t‖ := by
      have := norm_sub_norm_le (x - y₀) (x - t - y₀)
      rw [show x - y₀ - (x - t - y₀) = t by abel] at this
      linarith
    simp [truncForce, ht]

/-- the frozen field off the support of the spatial density, convolution form:
`F(x) = ∫ ρ(y) K_s(x - y) dy` for `a < |x - y₀|`, every real `s` -/
theorem rieszFieldSmooth_eq_integral_of_far {d : ℕ} (s : ℝ) {f : Phase d → ℝ}
    (hρ : ContDiff ℝ 1 (spatialDensity f)) {y₀ : Pos d} {a : ℝ}
    (hsupp : tsupport (spatialDensity f) ⊆ Metric.closedBall y₀ a) {x : Pos d}
    (hx : a < ‖x - y₀‖) :
    rieszFieldSmooth s f x = ∫ y, spatialDensity f y • rieszForce s (x - y) := by
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by rw [Measure.neg]; exact hneg.map_eq⟩
  unfold rieszFieldSmooth
  rw [neg_integral_potential_smul_gradient_eq s hρ hsupp hx]
  have h2 := integral_sub_left_eq_self (μ := volume)
    (fun y => spatialDensity f y • rieszForce s (x - y)) x
  simp only [sub_sub_cancel] at h2
  exact h2

/-- G4a physical part, reusable form (l.7739-7745): derivative bounds of the field of a separated
component, `|∇^k F(x)| ≤ ((|x-y₀|-a)/2)^{-(s+1)} ‖∇^k ρ‖₁` -/
theorem norm_iteratedFDeriv_rieszFieldSmooth_le {d : ℕ} {s : ℝ} (hs : -1 ≤ s) {f : Phase d → ℝ}
    (hρ : ContDiff ℝ ∞ (spatialDensity f)) {y₀ : Pos d} {a : ℝ}
    (hsupp : tsupport (spatialDensity f) ⊆ Metric.closedBall y₀ a) (k : ℕ) {x : Pos d}
    (hx : a < ‖x - y₀‖) :
    ‖iteratedFDeriv ℝ k (rieszFieldSmooth s f) x‖ ≤
      ((‖x - y₀‖ - a) / 2) ^ (-(s + 1)) * ∫ y, ‖iteratedFDeriv ℝ k (spatialDensity f) y‖ := by
  set δ := (‖x - y₀‖ - a) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hcs : HasCompactSupport (spatialDensity f) :=
    HasCompactSupport.intro (isCompact_closedBall y₀ a) fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hm => hz (hsupp hm)
  have hev : rieszFieldSmooth s f =ᶠ[𝓝 x]
      (truncForce s δ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] spatialDensity f) := by
    have hU : IsOpen {x' : Pos d | a + δ < ‖x' - y₀‖} :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    filter_upwards [hU.mem_nhds (show a + δ < ‖x - y₀‖ by rw [hδdef]; linarith)] with x' hx'
    exact rieszFieldSmooth_eq_conv_truncForce s (hρ.of_le (by simp)) hδ hsupp hx'.le
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  refine (norm_iteratedFDeriv_conv_truncForce_le hs hδ k _ (hρ.of_le (by simp)) hcs x).trans ?_
  have hI0 : 0 ≤ ∫ y, ‖iteratedFDeriv ℝ k (spatialDensity f) y‖ :=
    integral_nonneg fun y => norm_nonneg _
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Pos d →L[ℝ] Pos d).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]; exact ContinuousLinearMap.opNorm_lsmul_le
  have := Real.rpow_nonneg hδ.le (-(s + 1))
  calc _ ≤ 1 * δ ^ (-(s + 1)) * ∫ y, ‖iteratedFDeriv ℝ k (spatialDensity f) y‖ := by gcongr
    _ = _ := by rw [one_mul]

end KineticRiesz.Impl.LaneH
