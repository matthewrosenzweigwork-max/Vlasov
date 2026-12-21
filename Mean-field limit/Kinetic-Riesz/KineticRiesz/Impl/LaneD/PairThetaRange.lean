module

public import KineticRiesz.LaneG.PairOrbit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue

/-!
# th:failure (i), node Fi3a part a-c: range and monotonicity of the scattering angle

Author: worker-D. Reviewer: worker-B. Helper on the path of `pairCentral_spec_ae` (hspec), which
feeds th:failure (iv) Fiv2/Fiv3 and (v) Fv5c; monotonicity feeds I1-pos/I1-log (uniqueness of Ψ).

Source: eq:angle (l.5858-5860), `θ = ∫₀¹ ((1 - η u^s)/(1 - η) - u²)^{-1/2} du` for `s > 0`, and
l.5896-5898, `θ = ∫₀¹ b/√(b²(1-u²) - 2 log u)` for `s = 0`; "θ near π/4" (l.5841-5853) needs
every `θ ∈ (0, π/2)` to be attained.

* `integral_dom`: `∫₀¹ (1 - u²)^{-1/2} = π/2` (FTC with `arcsin`);
* both integrands are dominated by `(1 - u²)^{-1/2}` on `(0,1)` (`η ∈ [0,1)` resp. `b ≥ 0`);
* `thetaPos s` is continuous and strictly antitone on `[0,1)`, equals `π/2` at `0`, tends to `0`
  at `1⁻`; `thetaLog` is continuous on `[0,∞)`, strictly monotone on `(0,∞)`, equals `0` at `0`,
  tends to `π/2` at `∞`;
* `exists_pairTheta_eq`: every `θ ∈ (0, π/2)` is `pairTheta s e` for an `e` in the parameter
  domain (`0 < e < 1` for `s > 0`, `0 < e` for `s = 0`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairThetaRange

open MeasureTheory Set Filter Topology intervalIntegral KineticRiesz.LaneG
open scoped Interval

/-! ### The dominating function `(1 - u²)^{-1/2}` -/

theorem rpow_neg_half_eq {y : ℝ} (hy : 0 ≤ y) : y ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt y := by
  rw [Real.rpow_neg hy, Real.sqrt_eq_rpow]
  exact (one_div _).symm

theorem one_sub_sq_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < 1 - u ^ 2 := by
  nlinarith [hu.1, hu.2]

theorem hasDerivAt_arcsin' {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Real.arcsin ((1 - u ^ 2) ^ (-(1 / 2 : ℝ))) u := by
  rw [rpow_neg_half_eq (one_sub_sq_pos hu).le]
  exact Real.hasDerivAt_arcsin (by linarith [hu.1]) hu.2.ne

theorem dom_nonneg (u : ℝ) : 0 ≤ (1 - u ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rcases le_or_gt 0 (1 - u ^ 2) with h | h
  · exact Real.rpow_nonneg h _
  · rw [Real.rpow_def_of_neg h]
    -- `(-1/2) * π` cosine branch: rewrite into the nonnegative form
    have : Real.cos (-(1 / 2 : ℝ) * Real.pi) = 0 := by
      rw [neg_mul, Real.cos_neg, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]
    rw [this, mul_zero]

theorem domInt : IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact integrableOn_deriv_of_nonneg Real.continuous_arcsin.continuousOn
    (fun u hu => hasDerivAt_arcsin' hu) (fun u _ => dom_nonneg u)

/-- `∫₀¹ (1 - u²)^{-1/2} du = π/2`. -/
theorem integral_dom : ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ (-(1 / 2 : ℝ)) = Real.pi / 2 := by
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one Real.continuous_arcsin.continuousOn
    (fun u hu => hasDerivAt_arcsin' hu) domInt]
  simp [Real.arcsin_one, Real.arcsin_zero]

/-! ### Generic dominated-convergence wrappers on `(0,1)` -/

theorem ae_Ioo {p : ℝ → Prop} (h : ∀ u ∈ Ioo (0 : ℝ) 1, p u) :
    ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ι (0 : ℝ) 1 → p u := by
  have h1 : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ ({1} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton)
  filter_upwards [h1] with u hu hmem
  rw [uIoc_of_le zero_le_one] at hmem
  exact h u ⟨hmem.1, lt_of_le_of_ne hmem.2 (fun h' => hu (mem_singleton_iff.2 h'))⟩

theorem intervalIntegrable_of_dom {f : ℝ → ℝ} (hm : Measurable f)
    (h : ∀ u ∈ Ioo (0 : ℝ) 1, ‖f u‖ ≤ (1 - u ^ 2) ^ (-(1 / 2 : ℝ))) :
    IntervalIntegrable f volume 0 1 :=
  domInt.mono_fun hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_uIoc).2 (ae_Ioo fun u hu =>
      (h u hu).trans (Real.le_norm_self _)))

theorem tendsto_of_dom {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {F : ι → ℝ → ℝ}
    {f : ℝ → ℝ} (hm : ∀ i, Measurable (F i))
    (hb : ∀ᶠ i in l, ∀ u ∈ Ioo (0 : ℝ) 1, ‖F i u‖ ≤ (1 - u ^ 2) ^ (-(1 / 2 : ℝ)))
    (hl : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun i => F i u) l (𝓝 (f u))) :
    Tendsto (fun i => ∫ u in (0 : ℝ)..1, F i u) l (𝓝 (∫ u in (0 : ℝ)..1, f u)) :=
  tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun i => (hm i).aestronglyMeasurable)
    (hb.mono fun _ h => ae_Ioo h) domInt (ae_Ioo hl)

theorem integral_lt_of_lt {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (h : ∀ u ∈ Ioo (0 : ℝ) 1, f u < g u) :
    ∫ u in (0 : ℝ)..1, f u < ∫ u in (0 : ℝ)..1, g u := by
  refine integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero zero_le_one hf hg ?_ ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [ae_Ioo fun u hu => (h u hu).le] with u hu hmem
    exact hu (by rwa [uIoc_of_le zero_le_one])
  · intro h0
    have h1 := measure_mono_null (fun u hu => h u hu) h0
    rw [Measure.restrict_apply' measurableSet_Ioc, inter_eq_left.2 Ioo_subset_Ioc_self,
      Real.volume_Ioo] at h1
    norm_num at h1

/-! ### `s > 0`: `thetaPos` -/

theorem basePos_eq {s η u : ℝ} (hη : η ≠ 1) :
    (1 - η * u ^ s) / (1 - η) - u ^ 2 = (1 - u ^ 2) + η / (1 - η) * (1 - u ^ s) := by
  have h : 1 - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  field_simp
  ring

theorem basePos_ge {s η u : ℝ} (hs : 0 < s) (hη : η ∈ Ico (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    1 - u ^ 2 ≤ (1 - η * u ^ s) / (1 - η) - u ^ 2 := by
  rw [basePos_eq hη.2.ne]
  have h1 : 0 ≤ η / (1 - η) := div_nonneg hη.1 (by linarith [hη.2])
  have h2 : 0 ≤ 1 - u ^ s := sub_nonneg.2 (Real.rpow_le_one hu.1.le hu.2.le hs.le)
  nlinarith

theorem measurable_thetaPos_integrand (s η : ℝ) :
    Measurable fun u : ℝ => ((1 - η * u ^ s) / (1 - η) - u ^ 2) ^ (-(1 / 2 : ℝ)) := by
  fun_prop

theorem thetaPos_integrand_nonneg {s η u : ℝ} (hs : 0 < s) (hη : η ∈ Ico (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ ((1 - η * u ^ s) / (1 - η) - u ^ 2) ^ (-(1 / 2 : ℝ)) :=
  Real.rpow_nonneg ((one_sub_sq_pos hu).le.trans (basePos_ge hs hη hu)) _

theorem norm_thetaPos_integrand_le {s η u : ℝ} (hs : 0 < s) (hη : η ∈ Ico (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖((1 - η * u ^ s) / (1 - η) - u ^ 2) ^ (-(1 / 2 : ℝ))‖ ≤ (1 - u ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.norm_of_nonneg (thetaPos_integrand_nonneg hs hη hu)]
  exact Real.rpow_le_rpow_of_nonpos (one_sub_sq_pos hu) (basePos_ge hs hη hu) (by norm_num)

theorem intervalIntegrable_thetaPos {s η : ℝ} (hs : 0 < s) (hη : η ∈ Ico (0 : ℝ) 1) :
    IntervalIntegrable (fun u : ℝ => ((1 - η * u ^ s) / (1 - η) - u ^ 2) ^ (-(1 / 2 : ℝ)))
      volume 0 1 :=
  intervalIntegrable_of_dom (measurable_thetaPos_integrand s η)
    fun _ hu => norm_thetaPos_integrand_le hs hη hu

theorem continuousAt_thetaPos_integrand {s η₀ u : ℝ} (hs : 0 < s) (hη₀ : η₀ ∈ Ico (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun η : ℝ => ((1 - η * u ^ s) / (1 - η) - u ^ 2) ^ (-(1 / 2 : ℝ))) η₀ := by
  have hne : 1 - η₀ ≠ 0 := by linarith [hη₀.2]
  have hb : (1 - η₀ * u ^ s) / (1 - η₀) - u ^ 2 ≠ 0 :=
    ((one_sub_sq_pos hu).trans_le (basePos_ge hs hη₀ hu)).ne'
  exact (((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
    (continuousAt_const.sub continuousAt_id) hne).sub continuousAt_const).rpow_const (Or.inl hb)

theorem continuousOn_thetaPos {s : ℝ} (hs : 0 < s) :
    ContinuousOn (PairAngle.thetaPos s) (Ico 0 1) := by
  intro η₀ hη₀
  unfold ContinuousWithinAt PairAngle.thetaPos
  exact tendsto_of_dom (fun η => measurable_thetaPos_integrand s η)
    (eventually_nhdsWithin_of_forall fun η hη _ hu => norm_thetaPos_integrand_le hs hη hu)
    fun u hu => (continuousAt_thetaPos_integrand hs hη₀ hu).tendsto.mono_left nhdsWithin_le_nhds

theorem thetaPos_zero (s : ℝ) : PairAngle.thetaPos s 0 = Real.pi / 2 := by
  unfold PairAngle.thetaPos
  simp only [zero_mul, sub_zero, div_one]
  exact integral_dom

theorem tendsto_ratio_one : Tendsto (fun η : ℝ => η / (1 - η)) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun η : ℝ => 1 - η) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun η : ℝ => 1 - η) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact sub_pos.2 hη
  have h2 : Tendsto (fun η : ℝ => η) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact (h2.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h1)).congr fun η => by
    simp [div_eq_mul_inv]

theorem tendsto_thetaPos_integrand_one {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun η : ℝ => ((1 - η * u ^ s) / (1 - η) - u ^ 2) ^ (-(1 / 2 : ℝ))) (𝓝[<] 1)
      (𝓝 0) := by
  have hc : 0 < 1 - u ^ s := sub_pos.2 (Real.rpow_lt_one hu.1.le hu.2 hs)
  have hb : Tendsto (fun η : ℝ => (1 - u ^ 2) + η / (1 - η) * (1 - u ^ s)) (𝓝[<] 1) atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_ratio_one.atTop_mul_const hc)
  refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hb).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  simp only [Function.comp_apply]
  rw [basePos_eq (ne_of_lt hη)]

theorem tendsto_thetaPos_one {s : ℝ} (hs : 0 < s) :
    Tendsto (PairAngle.thetaPos s) (𝓝[<] 1) (𝓝 0) := by
  have h := tendsto_of_dom (l := 𝓝[<] (1 : ℝ)) (f := fun _ => (0 : ℝ))
    (fun η => measurable_thetaPos_integrand s η)
    (by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with η hη u hu
      exact norm_thetaPos_integrand_le hs ⟨hη.1.le, hη.2⟩ hu)
    fun u hu => tendsto_thetaPos_integrand_one hs hu
  simp only [intervalIntegral.integral_zero] at h
  exact h

theorem strictAntiOn_thetaPos {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (PairAngle.thetaPos s) (Ico 0 1) := by
  intro η₁ h₁ η₂ h₂ h12
  unfold PairAngle.thetaPos
  refine integral_lt_of_lt (intervalIntegrable_thetaPos hs h₂) (intervalIntegrable_thetaPos hs h₁)
    fun u hu => ?_
  have hc : 0 < 1 - u ^ s := sub_pos.2 (Real.rpow_lt_one hu.1.le hu.2 hs)
  have hr : η₁ / (1 - η₁) < η₂ / (1 - η₂) := by
    rw [div_lt_div_iff₀ (by linarith [h₁.2]) (by linarith [h₂.2])]
    nlinarith
  refine Real.rpow_lt_rpow_of_neg ((one_sub_sq_pos hu).trans_le (basePos_ge hs h₁ hu)) ?_
    (by norm_num)
  rw [basePos_eq h₁.2.ne, basePos_eq h₂.2.ne]
  nlinarith

theorem exists_thetaPos_eq {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    ∃ η ∈ Ioo (0 : ℝ) 1, PairAngle.thetaPos s η = θ := by
  obtain ⟨b, hbθ, hb⟩ := (((tendsto_thetaPos_one hs).eventually (Iio_mem_nhds hθ.1)).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  have hc : ContinuousOn (PairAngle.thetaPos s) (Icc 0 b) :=
    (continuousOn_thetaPos hs).mono (Icc_subset_Ico_right hb.2)
  obtain ⟨η, hη, hηθ⟩ := intermediate_value_Icc' hb.1.le hc
    ⟨le_of_lt hbθ, by rw [thetaPos_zero]; exact hθ.2.le⟩
  refine ⟨η, ⟨lt_of_le_of_ne hη.1 fun h => ?_, hη.2.trans_lt hb.2⟩, hηθ⟩
  rw [← h, thetaPos_zero] at hηθ
  linarith [hθ.2]

/-! ### `s = 0`: `thetaLog` -/

theorem baseLog_pos {b u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < b ^ 2 * (1 - u ^ 2) - 2 * Real.log u := by
  have h1 := Real.log_neg hu.1 hu.2
  have h2 : 0 ≤ b ^ 2 * (1 - u ^ 2) := mul_nonneg (sq_nonneg b) (one_sub_sq_pos hu).le
  linarith

theorem measurable_thetaLog_integrand (b : ℝ) :
    Measurable fun u : ℝ => b / Real.sqrt (b ^ 2 * (1 - u ^ 2) - 2 * Real.log u) := by
  fun_prop

/-- For `b > 0`, the `s = 0` integrand is `((1 - u²) + (-2 log u)/b²)^{-1/2}`. -/
theorem thetaLog_integrand_eq {b u : ℝ} (hb : 0 < b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    b / Real.sqrt (b ^ 2 * (1 - u ^ 2) - 2 * Real.log u) =
      ((1 - u ^ 2) + (-2 * Real.log u) / b ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hb2 : 0 < b ^ 2 := pow_pos hb 2
  have hL : 0 < -2 * Real.log u := by linarith [Real.log_neg hu.1 hu.2]
  have hp : 0 < (1 - u ^ 2) + (-2 * Real.log u) / b ^ 2 :=
    add_pos (one_sub_sq_pos hu) (div_pos hL hb2)
  have he : b ^ 2 * (1 - u ^ 2) - 2 * Real.log u =
      b ^ 2 * ((1 - u ^ 2) + (-2 * Real.log u) / b ^ 2) := by
    field_simp
    ring
  rw [rpow_neg_half_eq hp.le, he, Real.sqrt_mul hb2.le, Real.sqrt_sq hb.le]
  have : 0 < Real.sqrt ((1 - u ^ 2) + (-2 * Real.log u) / b ^ 2) := Real.sqrt_pos.2 hp
  field_simp

theorem thetaLog_integrand_nonneg {b u : ℝ} (hb : 0 ≤ b) :
    0 ≤ b / Real.sqrt (b ^ 2 * (1 - u ^ 2) - 2 * Real.log u) :=
  div_nonneg hb (Real.sqrt_nonneg _)

theorem norm_thetaLog_integrand_le {b u : ℝ} (hb : 0 ≤ b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖b / Real.sqrt (b ^ 2 * (1 - u ^ 2) - 2 * Real.log u)‖ ≤ (1 - u ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.norm_of_nonneg (thetaLog_integrand_nonneg hb)]
  rcases hb.lt_or_eq with hb | hb
  · rw [thetaLog_integrand_eq hb hu]
    have hL : 0 < -2 * Real.log u := by linarith [Real.log_neg hu.1 hu.2]
    exact Real.rpow_le_rpow_of_nonpos (one_sub_sq_pos hu)
      (le_add_of_nonneg_right (div_pos hL (pow_pos hb 2)).le) (by norm_num)
  · rw [← hb, zero_div]
    exact dom_nonneg u

theorem continuousAt_thetaLog_integrand {b₀ u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun b : ℝ => b / Real.sqrt (b ^ 2 * (1 - u ^ 2) - 2 * Real.log u)) b₀ := by
  have hne : Real.sqrt (b₀ ^ 2 * (1 - u ^ 2) - 2 * Real.log u) ≠ 0 :=
    (Real.sqrt_pos.2 (baseLog_pos hu)).ne'
  exact continuousAt_id.div
    ((((continuousAt_id.pow 2).mul continuousAt_const).sub continuousAt_const).sqrt) hne

theorem continuousOn_thetaLog : ContinuousOn PairAngle.thetaLog (Ici 0) := by
  intro b₀ _
  unfold ContinuousWithinAt PairAngle.thetaLog
  exact tendsto_of_dom (fun b => measurable_thetaLog_integrand b)
    (eventually_nhdsWithin_of_forall fun b hb _ hu => norm_thetaLog_integrand_le hb hu)
    fun u hu => (continuousAt_thetaLog_integrand hu).tendsto.mono_left nhdsWithin_le_nhds

theorem thetaLog_zero : PairAngle.thetaLog 0 = 0 := by
  simp [PairAngle.thetaLog]

theorem tendsto_thetaLog_atTop : Tendsto PairAngle.thetaLog atTop (𝓝 (Real.pi / 2)) := by
  have h := tendsto_of_dom (l := (atTop : Filter ℝ))
    (f := fun u => (1 - u ^ 2) ^ (-(1 / 2 : ℝ)))
    (fun b => measurable_thetaLog_integrand b)
    (by
      filter_upwards [eventually_ge_atTop 0] with b hb u hu
      exact norm_thetaLog_integrand_le hb hu)
    (fun u hu => by
      have hL : Tendsto (fun b : ℝ => (1 - u ^ 2) + (-2 * Real.log u) / b ^ 2) atTop
          (𝓝 ((1 - u ^ 2) + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
      rw [add_zero] at hL
      have hc : ContinuousAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (1 - u ^ 2) :=
        Real.continuousAt_rpow_const _ _ (Or.inl (one_sub_sq_pos hu).ne')
      refine (hc.tendsto.comp hL).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with b hb
      exact (thetaLog_integrand_eq hb hu).symm)
  rw [integral_dom] at h
  exact h

theorem strictMonoOn_thetaLog : StrictMonoOn PairAngle.thetaLog (Ioi 0) := by
  intro b₁ h₁ b₂ h₂ h12
  have h₁' : (0 : ℝ) ≤ b₁ := le_of_lt h₁
  have h₂' : (0 : ℝ) ≤ b₂ := le_of_lt h₂
  unfold PairAngle.thetaLog
  refine integral_lt_of_lt
    (intervalIntegrable_of_dom (measurable_thetaLog_integrand b₁)
      fun _ hu => norm_thetaLog_integrand_le h₁' hu)
    (intervalIntegrable_of_dom (measurable_thetaLog_integrand b₂)
      fun _ hu => norm_thetaLog_integrand_le h₂' hu) fun u hu => ?_
  rw [thetaLog_integrand_eq h₁ hu, thetaLog_integrand_eq h₂ hu]
  have hL : 0 < -2 * Real.log u := by linarith [Real.log_neg hu.1 hu.2]
  have hlt : (-2 * Real.log u) / b₂ ^ 2 < (-2 * Real.log u) / b₁ ^ 2 :=
    div_lt_div_of_pos_left hL (pow_pos h₁ 2) (pow_lt_pow_left₀ h12 h₁' two_ne_zero)
  exact Real.rpow_lt_rpow_of_neg (add_pos (one_sub_sq_pos hu) (div_pos hL (pow_pos h₂ 2)))
    (by linarith) (by norm_num)

theorem exists_thetaLog_eq {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    ∃ b ∈ Ioi (0 : ℝ), PairAngle.thetaLog b = θ := by
  obtain ⟨c, hcθ, hc⟩ := ((tendsto_thetaLog_atTop.eventually (Ioi_mem_nhds hθ.2)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨b, hb, hbθ⟩ := intermediate_value_Icc hc.le (continuousOn_thetaLog.mono Icc_subset_Ici_self)
    ⟨by rw [thetaLog_zero]; exact hθ.1.le, le_of_lt hcθ⟩
  refine ⟨b, lt_of_le_of_ne hb.1 fun h => ?_, hbθ⟩
  rw [← h, thetaLog_zero] at hbθ
  linarith [hθ.1]

/-! ### Range of `pairTheta` on the parameter domain -/

/-- Every `θ ∈ (0, π/2)` is a scattering angle `pairTheta s e` with `e` in the parameter domain of
`IsPairParamDomain` (`0 < e < 1` for `s > 0`, `0 < e` for `s = 0`). -/
theorem exists_pairTheta_eq {s θ : ℝ} (hs : 0 ≤ s) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    ∃ e : ℝ, (0 < s → 0 < e ∧ e < 1) ∧ (s = 0 → 0 < e) ∧ pairTheta s e = θ := by
  rcases hs.lt_or_eq with hs | hs
  · obtain ⟨η, hη, hηθ⟩ := exists_thetaPos_eq hs hθ
    exact ⟨η, fun _ => hη, fun h => absurd h hs.ne', by simp [pairTheta, hs.ne', hηθ]⟩
  · obtain ⟨b, hb, hbθ⟩ := exists_thetaLog_eq hθ
    exact ⟨b, fun h => absurd hs.symm h.ne', fun _ => hb, by simp [pairTheta, ← hs, hbθ]⟩

end KineticRiesz.Impl.LaneD.PairThetaRange
