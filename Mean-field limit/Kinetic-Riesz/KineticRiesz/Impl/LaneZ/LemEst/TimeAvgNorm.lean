module

public import KineticRiesz.Impl.LaneF.TimeAvg
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# lem:est, LE-18a: the abstract time-average `L²` layer (lane Z, Sonnet 5.5)

Source l.4176-4200: for `|F_u| ≤ X_u` pointwise and `E[X_u X_{u'}] ≤ K kerMin_p((u'-u)/b)` on `(0,τ]²`,
`‖∫_0^τ F_u du‖_2 ≤ (K b (∫ kerMin_p) τ)^{1/2}`.  One statement serves `V` (corollary `avg_eLpNorm_le_scaled`, `τ⁻¹ ∫ H`), `U` and `L` (corollary `avg_eLpNorm_le_weighted`,
`∫ (1-u/τ) H` and `∫ (1-u/τ) ∇_v H`, `E = Pos d →L[ℝ] ℝ`) for the joint measure `ν = densMeas μ_i ⊗ densMeas μ_j` and for the one-fixed measures.

Statement owner: lane T (`Workers/T/notes/LE18a_STATEMENT.lean.txt`).  One hypothesis is added to T's text and approved by the coordinator:
the joint measurability `hF` of `F` (v2 of T's statement, sha 43bdcd56).  Without it the statement is false (`eLpNorm = ∞` for a non-measurable time integral; counterexample in
`Workers/Z/notes/LE18a_STATEMENT.txt`).  Internal helper; the consumer discharges `hF`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneZ.LemEst

open KineticRiesz.Impl.LaneF

/-- Pointwise bound: `‖∫_0^τ F_u(ω) du‖ₑ ≤ ∫⁻_{(0,τ]} X_u(ω) du`. -/
theorem enorm_timeInt_le {Ω : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : ℝ → Ω → E) (X : ℝ → Ω → ℝ≥0∞) {τ : ℝ} (hτ : 0 < τ)
    (hbound : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ ω, ENNReal.ofReal ‖F u ω‖ ≤ X u ω) (ω : Ω) :
    ‖∫ u in (0 : ℝ)..τ, F u ω‖ₑ ≤ ∫⁻ u in Ioc (0 : ℝ) τ, X u ω := by
  rw [intervalIntegral.integral_of_le hτ.le]
  calc ‖∫ u in Ioc (0 : ℝ) τ, F u ω‖ₑ ≤ ∫⁻ u in Ioc (0 : ℝ) τ, ‖F u ω‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ u in Ioc (0 : ℝ) τ, X u ω :=
        setLIntegral_mono' measurableSet_Ioc (fun u hu => by
          rw [← ofReal_norm]; exact hbound u hu ω)

/-- Joint measurability of `F` gives measurability of the time integral. -/
theorem aesm_timeInt_of_prod {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure Ω) [SFinite ν] (F : ℝ → Ω → E) {τ : ℝ} (hτ : 0 < τ)
    (hF : AEStronglyMeasurable (fun q : Ω × ℝ => F q.2 q.1)
      (ν.prod (volume.restrict (Ioc (0 : ℝ) τ)))) :
    AEStronglyMeasurable (fun ω => ∫ u in (0 : ℝ)..τ, F u ω) ν := by
  have h := hF.integral_prod_right'
  simpa [intervalIntegral.integral_of_le hτ.le] using h

/-- LE-18a, `hI` variant: the same bound with the measurability hypothesis placed on the time integral itself
(`hF` implies `hI`).  Needed for `gradL`, where `∫ F` is only known to be a.e. equal to a measurable function. -/
theorem avg_eLpNorm_le_of_integral_aesm {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure Ω) [SFinite ν] (F : ℝ → Ω → E) (X : ℝ → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) {b p τ : ℝ}
    (hI : AEStronglyMeasurable (fun ω => ∫ u in (0 : ℝ)..τ, F u ω) ν)
    (hb : 0 < b) (hτ : 0 < τ) (K : ℝ≥0∞)
    (hbound : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ ω, ENNReal.ofReal ‖F u ω‖ ≤ X u ω)
    (hK : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ u' ∈ Ioc (0 : ℝ) τ,
      ∫⁻ ω, X u ω * X u' ω ∂ν ≤ K * ENNReal.ofReal (kerMin p ((u' - u) / b))) :
    eLpNorm (fun ω => ∫ u in (0 : ℝ)..τ, F u ω) 2 ν ≤
      (K * ENNReal.ofReal b * (∫⁻ s, ENNReal.ofReal (kerMin p s)) * ENNReal.ofReal τ) ^
        ((1 : ℝ) / 2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hI]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc ∫⁻ ω, ‖∫ u in (0 : ℝ)..τ, F u ω‖ₑ ^ 2 ∂ν
      ≤ ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) τ, X u ω) ^ 2 ∂ν :=
        lintegral_mono (fun ω => pow_le_pow_left' (enorm_timeInt_le F X hτ hbound ω) 2)
    _ ≤ _ := lintegral_sq_timeInt_le ν X hX hb K hK

/-- LE-18a, node `avg_eLpNorm_le` (T's v2 statement, sha 43bdcd56: T's statement plus the measurability hypothesis `hF`):
the `L²(ν)` norm of a time integral.  A corollary of `avg_eLpNorm_le_of_integral_aesm`. -/
theorem avg_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure Ω) [SFinite ν] (F : ℝ → Ω → E) (X : ℝ → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) {b p τ : ℝ}
    (hF : AEStronglyMeasurable (fun q : Ω × ℝ => F q.2 q.1)
      (ν.prod (volume.restrict (Ioc (0 : ℝ) τ))))
    (hb : 0 < b) (hτ : 0 < τ) (K : ℝ≥0∞)
    (hbound : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ ω, ENNReal.ofReal ‖F u ω‖ ≤ X u ω)
    (hK : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ u' ∈ Ioc (0 : ℝ) τ,
      ∫⁻ ω, X u ω * X u' ω ∂ν ≤ K * ENNReal.ofReal (kerMin p ((u' - u) / b))) :
    eLpNorm (fun ω => ∫ u in (0 : ℝ)..τ, F u ω) 2 ν ≤
      (K * ENNReal.ofReal b * (∫⁻ s, ENNReal.ofReal (kerMin p s)) * ENNReal.ofReal τ) ^
        ((1 : ℝ) / 2) :=
  avg_eLpNorm_le_of_integral_aesm ν F X hX (aesm_timeInt_of_prod ν F hτ hF) hb hτ K hbound hK

/-- LE-18a with `hF` replaced by joint strong measurability of `(u, ω) ↦ F u ω` (same shape as `hX`). -/
theorem avg_eLpNorm_le_of_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure Ω) [SFinite ν] (F : ℝ → Ω → E) (X : ℝ → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) {b p τ : ℝ}
    (hFs : StronglyMeasurable (Function.uncurry F))
    (hb : 0 < b) (hτ : 0 < τ) (K : ℝ≥0∞)
    (hbound : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ ω, ENNReal.ofReal ‖F u ω‖ ≤ X u ω)
    (hK : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ u' ∈ Ioc (0 : ℝ) τ,
      ∫⁻ ω, X u ω * X u' ω ∂ν ≤ K * ENNReal.ofReal (kerMin p ((u' - u) / b))) :
    eLpNorm (fun ω => ∫ u in (0 : ℝ)..τ, F u ω) 2 ν ≤
      (K * ENNReal.ofReal b * (∫⁻ s, ENNReal.ofReal (kerMin p s)) * ENNReal.ofReal τ) ^
        ((1 : ℝ) / 2) :=
  avg_eLpNorm_le ν F X hX
    ((hFs.comp_measurable measurable_swap).aestronglyMeasurable) hb hτ K hbound hK

/-- (V), `hI` variant: the `1/τ`-normalised time average (`hI` is about the *unscaled* integral). -/
theorem avg_eLpNorm_le_scaled_of_integral_aesm {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure Ω) [SFinite ν] (F : ℝ → Ω → E) (X : ℝ → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) {b p τ : ℝ}
    (hI : AEStronglyMeasurable (fun ω => ∫ u in (0 : ℝ)..τ, F u ω) ν)
    (hb : 0 < b) (hτ : 0 < τ) (K : ℝ≥0∞)
    (hbound : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ ω, ENNReal.ofReal ‖F u ω‖ ≤ X u ω)
    (hK : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ u' ∈ Ioc (0 : ℝ) τ,
      ∫⁻ ω, X u ω * X u' ω ∂ν ≤ K * ENNReal.ofReal (kerMin p ((u' - u) / b))) :
    eLpNorm (fun ω => τ⁻¹ • ∫ u in (0 : ℝ)..τ, F u ω) 2 ν ≤
      ENNReal.ofReal τ⁻¹ * (K * ENNReal.ofReal b * (∫⁻ s, ENNReal.ofReal (kerMin p s)) *
        ENNReal.ofReal τ) ^ ((1 : ℝ) / 2) := by
  have h := avg_eLpNorm_le_of_integral_aesm ν F X hX hI hb hτ K hbound hK
  have h2 : eLpNorm (fun ω => τ⁻¹ • ∫ u in (0 : ℝ)..τ, F u ω) 2 ν =
      ENNReal.ofReal τ⁻¹ * eLpNorm (fun ω => ∫ u in (0 : ℝ)..τ, F u ω) 2 ν := by
    have := eLpNorm_const_smul (μ := ν) (p := 2) τ⁻¹ (fun ω => ∫ u in (0 : ℝ)..τ, F u ω)
    rw [Real.enorm_eq_ofReal (inv_nonneg.2 hτ.le)] at this
    exact this
  rw [h2]
  exact mul_le_mul' le_rfl h

/-- (V) The `1/τ`-normalised time average: `‖τ⁻¹ ∫_0^τ F_u du‖₂ ≤ τ⁻¹ ‖∫_0^τ F_u du‖₂-bound`. -/
theorem avg_eLpNorm_le_scaled {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure Ω) [SFinite ν] (F : ℝ → Ω → E) (X : ℝ → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) {b p τ : ℝ}
    (hF : AEStronglyMeasurable (fun q : Ω × ℝ => F q.2 q.1)
      (ν.prod (volume.restrict (Ioc (0 : ℝ) τ))))
    (hb : 0 < b) (hτ : 0 < τ) (K : ℝ≥0∞)
    (hbound : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ ω, ENNReal.ofReal ‖F u ω‖ ≤ X u ω)
    (hK : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ u' ∈ Ioc (0 : ℝ) τ,
      ∫⁻ ω, X u ω * X u' ω ∂ν ≤ K * ENNReal.ofReal (kerMin p ((u' - u) / b))) :
    eLpNorm (fun ω => τ⁻¹ • ∫ u in (0 : ℝ)..τ, F u ω) 2 ν ≤
      ENNReal.ofReal τ⁻¹ * (K * ENNReal.ofReal b * (∫⁻ s, ENNReal.ofReal (kerMin p s)) *
        ENNReal.ofReal τ) ^ ((1 : ℝ) / 2) :=
  avg_eLpNorm_le_scaled_of_integral_aesm ν F X hX (aesm_timeInt_of_prod ν F hτ hF) hb hτ K hbound hK

/-- (V), real-valued, in the shape of `avgV`: `τ⁻¹ * ∫_0^τ F_u du`. -/
theorem avg_eLpNorm_le_scaled_real {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (F : ℝ → Ω → ℝ) (X : ℝ → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) {b p τ : ℝ}
    (hF : AEStronglyMeasurable (fun q : Ω × ℝ => F q.2 q.1)
      (ν.prod (volume.restrict (Ioc (0 : ℝ) τ))))
    (hb : 0 < b) (hτ : 0 < τ) (K : ℝ≥0∞)
    (hbound : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ ω, ENNReal.ofReal ‖F u ω‖ ≤ X u ω)
    (hK : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ u' ∈ Ioc (0 : ℝ) τ,
      ∫⁻ ω, X u ω * X u' ω ∂ν ≤ K * ENNReal.ofReal (kerMin p ((u' - u) / b))) :
    eLpNorm (fun ω => τ⁻¹ * ∫ u in (0 : ℝ)..τ, F u ω) 2 ν ≤
      ENNReal.ofReal τ⁻¹ * (K * ENNReal.ofReal b * (∫⁻ s, ENNReal.ofReal (kerMin p s)) *
        ENNReal.ofReal τ) ^ ((1 : ℝ) / 2) := by
  simpa only [smul_eq_mul] using avg_eLpNorm_le_scaled ν F X hX hF hb hτ K hbound hK

/-- (V), real-valued, `hI` variant. -/
theorem avg_eLpNorm_le_scaled_real_of_integral_aesm {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (F : ℝ → Ω → ℝ) (X : ℝ → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) {b p τ : ℝ}
    (hI : AEStronglyMeasurable (fun ω => ∫ u in (0 : ℝ)..τ, F u ω) ν)
    (hb : 0 < b) (hτ : 0 < τ) (K : ℝ≥0∞)
    (hbound : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ ω, ENNReal.ofReal ‖F u ω‖ ≤ X u ω)
    (hK : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ u' ∈ Ioc (0 : ℝ) τ,
      ∫⁻ ω, X u ω * X u' ω ∂ν ≤ K * ENNReal.ofReal (kerMin p ((u' - u) / b))) :
    eLpNorm (fun ω => τ⁻¹ * ∫ u in (0 : ℝ)..τ, F u ω) 2 ν ≤
      ENNReal.ofReal τ⁻¹ * (K * ENNReal.ofReal b * (∫⁻ s, ENNReal.ofReal (kerMin p s)) *
        ENNReal.ofReal τ) ^ ((1 : ℝ) / 2) := by
  simpa only [smul_eq_mul] using
    avg_eLpNorm_le_scaled_of_integral_aesm ν F X hX hI hb hτ K hbound hK

/-- (U) and (L), `hI` variant: the `(1 - u/τ)`-weighted time integral (`E = ℝ` for `avgU`, `E = Pos d →L[ℝ] ℝ` for `gradL`);
the domination `hbound` is that of the *unweighted* `F`, `hI` is about the *weighted* integral. -/
theorem avg_eLpNorm_le_weighted_of_integral_aesm {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure Ω) [SFinite ν] (F : ℝ → Ω → E) (X : ℝ → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) {b p τ : ℝ}
    (hI : AEStronglyMeasurable (fun ω => ∫ u in (0 : ℝ)..τ, (1 - u / τ) • F u ω) ν)
    (hb : 0 < b) (hτ : 0 < τ) (K : ℝ≥0∞)
    (hbound : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ ω, ENNReal.ofReal ‖F u ω‖ ≤ X u ω)
    (hK : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ u' ∈ Ioc (0 : ℝ) τ,
      ∫⁻ ω, X u ω * X u' ω ∂ν ≤ K * ENNReal.ofReal (kerMin p ((u' - u) / b))) :
    eLpNorm (fun ω => ∫ u in (0 : ℝ)..τ, (1 - u / τ) • F u ω) 2 ν ≤
      (K * ENNReal.ofReal b * (∫⁻ s, ENNReal.ofReal (kerMin p s)) * ENNReal.ofReal τ) ^
        ((1 : ℝ) / 2) := by
  refine avg_eLpNorm_le_of_integral_aesm ν (fun u ω => (1 - u / τ) • F u ω) X hX hI hb hτ K ?_ hK
  intro u hu ω
  have h0 : 0 ≤ 1 - u / τ := by
    rw [sub_nonneg, div_le_one hτ]; exact hu.2
  have h1 : 1 - u / τ ≤ 1 := by
    have : 0 ≤ u / τ := div_nonneg hu.1.le hτ.le
    linarith
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hbound u hu ω)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- (U) and (L): the `(1 - u/τ)`-weighted time integral; the hypotheses are those on the *unweighted* `F`. -/
theorem avg_eLpNorm_le_weighted {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure Ω) [SFinite ν] (F : ℝ → Ω → E) (X : ℝ → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) {b p τ : ℝ}
    (hF : AEStronglyMeasurable (fun q : Ω × ℝ => F q.2 q.1)
      (ν.prod (volume.restrict (Ioc (0 : ℝ) τ))))
    (hb : 0 < b) (hτ : 0 < τ) (K : ℝ≥0∞)
    (hbound : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ ω, ENNReal.ofReal ‖F u ω‖ ≤ X u ω)
    (hK : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ u' ∈ Ioc (0 : ℝ) τ,
      ∫⁻ ω, X u ω * X u' ω ∂ν ≤ K * ENNReal.ofReal (kerMin p ((u' - u) / b))) :
    eLpNorm (fun ω => ∫ u in (0 : ℝ)..τ, (1 - u / τ) • F u ω) 2 ν ≤
      (K * ENNReal.ofReal b * (∫⁻ s, ENNReal.ofReal (kerMin p s)) * ENNReal.ofReal τ) ^
        ((1 : ℝ) / 2) := by
  have hsc : AEStronglyMeasurable (fun q : Ω × ℝ => (1 - q.2 / τ))
      (ν.prod (volume.restrict (Ioc (0 : ℝ) τ))) :=
    (measurable_const.sub (measurable_snd.div_const τ)).aestronglyMeasurable
  exact avg_eLpNorm_le_weighted_of_integral_aesm ν F X hX
    (aesm_timeInt_of_prod ν (fun u ω => (1 - u / τ) • F u ω) hτ (hsc.smul hF)) hb hτ K hbound hK

/-- (U), real-valued, in the shape of `avgU`: `∫_0^τ (1 - u/τ) * F_u du`. -/
theorem avg_eLpNorm_le_weighted_real {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (F : ℝ → Ω → ℝ) (X : ℝ → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) {b p τ : ℝ}
    (hF : AEStronglyMeasurable (fun q : Ω × ℝ => F q.2 q.1)
      (ν.prod (volume.restrict (Ioc (0 : ℝ) τ))))
    (hb : 0 < b) (hτ : 0 < τ) (K : ℝ≥0∞)
    (hbound : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ ω, ENNReal.ofReal ‖F u ω‖ ≤ X u ω)
    (hK : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ u' ∈ Ioc (0 : ℝ) τ,
      ∫⁻ ω, X u ω * X u' ω ∂ν ≤ K * ENNReal.ofReal (kerMin p ((u' - u) / b))) :
    eLpNorm (fun ω => ∫ u in (0 : ℝ)..τ, (1 - u / τ) * F u ω) 2 ν ≤
      (K * ENNReal.ofReal b * (∫⁻ s, ENNReal.ofReal (kerMin p s)) * ENNReal.ofReal τ) ^
        ((1 : ℝ) / 2) := by
  simpa only [smul_eq_mul] using avg_eLpNorm_le_weighted ν F X hX hF hb hτ K hbound hK

/-- (U), real-valued, `hI` variant. -/
theorem avg_eLpNorm_le_weighted_real_of_integral_aesm {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (F : ℝ → Ω → ℝ) (X : ℝ → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) {b p τ : ℝ}
    (hI : AEStronglyMeasurable (fun ω => ∫ u in (0 : ℝ)..τ, (1 - u / τ) * F u ω) ν)
    (hb : 0 < b) (hτ : 0 < τ) (K : ℝ≥0∞)
    (hbound : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ ω, ENNReal.ofReal ‖F u ω‖ ≤ X u ω)
    (hK : ∀ u ∈ Ioc (0 : ℝ) τ, ∀ u' ∈ Ioc (0 : ℝ) τ,
      ∫⁻ ω, X u ω * X u' ω ∂ν ≤ K * ENNReal.ofReal (kerMin p ((u' - u) / b))) :
    eLpNorm (fun ω => ∫ u in (0 : ℝ)..τ, (1 - u / τ) * F u ω) 2 ν ≤
      (K * ENNReal.ofReal b * (∫⁻ s, ENNReal.ofReal (kerMin p s)) * ENNReal.ofReal τ) ^
        ((1 : ℝ) / 2) := by
  simpa only [smul_eq_mul] using
    avg_eLpNorm_le_weighted_of_integral_aesm ν F X hX (by simpa only [smul_eq_mul] using hI)
      hb hτ K hbound hK

end KineticRiesz.Impl.LaneZ.LemEst
