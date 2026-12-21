module

public import KineticRiesz.LaneG.FailureSmoothConv
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import KineticRiesz.LaneG.FailureUStat

/-!
# th:failure, node F16d: entropy, marginal and test-function closeness under smoothing

Consumer: the provider (C4 marginal entropies, C5 energy, C9, C11/C12). Route (a) (approved): all
laws are `ν^{⊗N}.withDensity h` with `0 ≤ h ≤ C`; the `k`-marginal density is the fibre integral
of `h`, entropies are `∫ klFun h`, and everything is controlled by `∫ |h₁ - h₂|`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set KineticRiesz.LaneG KineticRiesz.Impl.LaneF InformationTheory
open scoped ENNReal

section KL

variable {α : Type*} [MeasurableSpace α]

/-- KL divergence of a density against its reference measure. -/
theorem klDiv_withDensity_ofReal (ν : Measure α) [IsFiniteMeasure ν] {h : α → ℝ}
    (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x)
    [IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (h x))] :
    klDiv (ν.withDensity fun x => ENNReal.ofReal (h x)) ν =
      ∫⁻ x, ENNReal.ofReal (klFun (h x)) ∂ν := by
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity ν hm.ennreal_ofReal] with x hx
  rw [hx, ENNReal.toReal_ofReal (h0 x)]

/-- A continuous function is `η`-close to Lipschitz on `[0, C]`. -/
theorem exists_approx_lipschitz {F : ℝ → ℝ} (hF : Continuous F) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a ∈ Icc 0 C, ∀ b ∈ Icc 0 C, |F a - F b| ≤ η + K * |a - b| := by
  rcases lt_or_ge C 0 with hC | hC
  · exact ⟨0, le_rfl, fun a ha b _ => absurd (ha.1.trans ha.2) (not_le.2 hC)⟩
  obtain ⟨ρ, hρ, hρF⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn) η hη
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hC)
    (continuous_abs.comp hF).continuousOn
  refine ⟨2 * |F x₀| / ρ, by positivity, fun a ha b hb => ?_⟩
  by_cases hab : |a - b| < ρ
  · have := hρF a ha b hb (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this
    nlinarith [abs_nonneg (a - b), show 0 ≤ 2 * |F x₀| / ρ by positivity]
  · push Not at hab
    have h1 : |F a| ≤ |F x₀| := hx₀ ha
    have h2 : |F b| ≤ |F x₀| := hx₀ hb
    have h3 : 2 * |F x₀| ≤ 2 * |F x₀| / ρ * |a - b| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
      exact mul_le_mul_of_nonneg_left hab (by positivity)
    calc |F a - F b| ≤ |F a| + |F b| := abs_sub _ _
      _ ≤ 2 * |F x₀| := by linarith
      _ ≤ η + 2 * |F x₀| / ρ * |a - b| := by linarith

/-- Transfer of `∫⁻ ofReal (F ∘ h)` between two `[0, C]`-valued densities. -/
theorem lintegral_ofReal_comp_le (ν : Measure α) [IsProbabilityMeasure ν] {F : ℝ → ℝ} {C η K : ℝ}
    (hη : 0 ≤ η) (hK : 0 ≤ K) (hFK : ∀ a ∈ Icc 0 C, ∀ b ∈ Icc 0 C, |F a - F b| ≤ η + K * |a - b|)
    {h₁ h₂ : α → ℝ} (hm₁ : Measurable h₁) (hm₂ : Measurable h₂)
    (hb₁ : ∀ x, h₁ x ∈ Icc 0 C) (hb₂ : ∀ x, h₂ x ∈ Icc 0 C) :
    ∫⁻ x, ENNReal.ofReal (F (h₁ x)) ∂ν ≤ ∫⁻ x, ENNReal.ofReal (F (h₂ x)) ∂ν +
      ENNReal.ofReal (η + K * ∫ x, |h₁ x - h₂ x| ∂ν) := by
  have hdm : Measurable fun x => |h₁ x - h₂ x| := continuous_abs.measurable.comp (hm₁.sub hm₂)
  have hd : Integrable (fun x => |h₁ x - h₂ x|) ν := by
    refine Integrable.of_bound (C := C) hdm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    obtain ⟨a1, a2⟩ := hb₁ x
    obtain ⟨b1, b2⟩ := hb₂ x
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hI : Integrable (fun x => η + K * |h₁ x - h₂ x|) ν := (integrable_const η).add (hd.const_mul K)
  calc ∫⁻ x, ENNReal.ofReal (F (h₁ x)) ∂ν
      ≤ ∫⁻ x, (ENNReal.ofReal (F (h₂ x)) + ENNReal.ofReal (η + K * |h₁ x - h₂ x|)) ∂ν := by
        refine lintegral_mono fun x => ?_
        refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add_le)
        have := hFK _ (hb₁ x) _ (hb₂ x)
        linarith [le_abs_self (F (h₁ x) - F (h₂ x))]
    _ = ∫⁻ x, ENNReal.ofReal (F (h₂ x)) ∂ν + ∫⁻ x, ENNReal.ofReal (η + K * |h₁ x - h₂ x|) ∂ν :=
        lintegral_add_right _ (ENNReal.measurable_ofReal.comp
          (measurable_const.add (measurable_const.mul hdm)))
    _ = ∫⁻ x, ENNReal.ofReal (F (h₂ x)) ∂ν + ENNReal.ofReal (η + K * ∫ x, |h₁ x - h₂ x| ∂ν) := by
        congr 1
        rw [← ofReal_integral_eq_lintegral_ofReal hI
          (Filter.Eventually.of_forall fun x => add_nonneg hη (mul_nonneg hK (abs_nonneg _))),
          integral_add (integrable_const η) (hd.const_mul K), integral_const_mul]
        simp

end KL

section Marginal

variable {d : ℕ} {f : Phase d → ℝ}

theorem measurable_append {k n : ℕ} :
    Measurable fun p : Config d k × Config d n => (Fin.append p.1 p.2 : Config d (k + n)) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; fun_prop
  · simp only [Fin.append_right]; fun_prop

/-- `f^{⊗(k+n)}` is the image of `f^{⊗k} ⊗ f^{⊗n}` under concatenation. -/
theorem prodLaw_add (hf : IsProbDensity f) (k n : ℕ) :
    prodLaw f (k + n) = ((prodLaw f k).prod (prodLaw f n)).map
      (fun p : Config d k × Config d n => (Fin.append p.1 p.2 : Config d (k + n))) := by
  have := restore_densMeas_isProb hf
  have : SigmaFinite (prodLaw f n) := by unfold prodLaw; infer_instance
  have : SigmaFinite (prodLaw f k) := by unfold prodLaw; infer_instance
  conv_lhs => unfold prodLaw
  refine Measure.pi_eq (μ := fun _ : Fin (k + n) => densMeas f) fun S hS => ?_
  have hpre : (fun p : Config d k × Config d n => (Fin.append p.1 p.2 : Config d (k + n))) ⁻¹'
      univ.pi S = (univ.pi fun i => S (Fin.castAdd n i)) ×ˢ (univ.pi fun j => S (Fin.natAdd k j)) := by
    ext ⟨a, b⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      exact ⟨fun i => by simpa [Fin.append_left] using h (Fin.castAdd n i),
        fun j => by simpa [Fin.append_right] using h (Fin.natAdd k j)⟩
    · rintro ⟨ha, hb⟩ i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simpa [Fin.append_left] using ha i
      · simpa [Fin.append_right] using hb j
  rw [Measure.map_apply measurable_append (MeasurableSet.univ_pi hS), hpre, Measure.prod_prod,
    prodLaw, prodLaw, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

/-- Fibre integral: the density of the first `k` coordinates. -/
@[expose] def mdens {k n : ℕ} (f : Phase d → ℝ) (h : Config d (k + n) → ℝ) (z : Config d k) : ℝ :=
  ∫ z', h (Fin.append z z') ∂(prodLaw f n)

theorem measurable_mdens {k n : ℕ} {h : Config d (k + n) → ℝ} (hm : Measurable h) (hf : IsProbDensity f) :
    Measurable (mdens (n := n) f h) := by
  have := restore_densMeas_isProb hf
  have : SigmaFinite (prodLaw f n) := by unfold prodLaw; infer_instance
  have hm' : StronglyMeasurable fun p : Config d k × Config d n => h (Fin.append p.1 p.2) :=
    (hm.comp measurable_append).stronglyMeasurable
  exact hm'.integral_prod_right'.measurable

theorem mdens_mem_Icc {k n : ℕ} {h : Config d (k + n) → ℝ} (hf : IsProbDensity f) {C : ℝ}
    (hb : ∀ Z, h Z ∈ Icc 0 C) (z : Config d k) : mdens (n := n) f h z ∈ Icc 0 C := by
  have := restore_densMeas_isProb hf
  have : IsProbabilityMeasure (prodLaw f n) := by unfold prodLaw; infer_instance
  refine ⟨integral_nonneg fun z' => (hb _).1, ?_⟩
  calc mdens f h z ≤ ∫ _z' : Config d n, C ∂(prodLaw f n) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z' => (hb _).1)
          (integrable_const C) (Filter.Eventually.of_forall fun z' => (hb _).2)
    _ = C := by simp

/-- **Marginal of a density law** (route (a)). -/
theorem marg_withDensity {k n : ℕ} (hf : IsProbDensity f) {h : Config d (k + n) → ℝ}
    (hm : Measurable h) {C : ℝ} (hb : ∀ Z, h Z ∈ Icc 0 C) :
    marg k n ((prodLaw f (k + n)).withDensity fun Z => ENNReal.ofReal (h Z)) =
      (prodLaw f k).withDensity fun z => ENNReal.ofReal (mdens (n := n) f h z) := by
  have := restore_densMeas_isProb hf
  have hPn : IsProbabilityMeasure (prodLaw f n) := by unfold prodLaw; infer_instance
  have hPk : IsProbabilityMeasure (prodLaw f k) := by unfold prodLaw; infer_instance
  have hproj : Measurable fun Z : Config d (k + n) => fun i : Fin k => Z (Fin.castAdd n i) := by
    fun_prop
  have hhm : Measurable fun Z => ENNReal.ofReal (h Z) := hm.ennreal_ofReal
  ext A hA
  rw [marg, Measure.map_apply hproj hA, withDensity_apply _ (hproj hA),
    withDensity_apply _ hA, prodLaw_add hf k n,
    setLIntegral_map (hproj hA) hhm measurable_append]
  have hpre : (fun p : Config d k × Config d n => (Fin.append p.1 p.2 : Config d (k + n))) ⁻¹'
      ((fun Z : Config d (k + n) => fun i : Fin k => Z (Fin.castAdd n i)) ⁻¹' A) = A ×ˢ univ := by
    ext ⟨a, b⟩
    simp [Fin.append_left]
  rw [hpre, setLIntegral_prod (fun p : Config d k × Config d n => ENNReal.ofReal (h (Fin.append p.1 p.2)))
    (show Measurable fun p : Config d k × Config d n => ENNReal.ofReal (h (Fin.append p.1 p.2))
      from hhm.comp measurable_append).aemeasurable]
  refine setLIntegral_congr_fun hA fun z _ => ?_
  rw [Measure.restrict_univ, mdens]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (Filter.Eventually.of_forall
    fun z' => (hb _).1)).symm
  refine Integrable.of_bound (C := C) (hm.comp (measurable_append.comp
    (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z' => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
  exact (hb _).2

/-- Fibre integration does not increase `L¹` distance. -/
theorem integral_abs_mdens_sub_le {k n : ℕ} (hf : IsProbDensity f) {h₁ h₂ : Config d (k + n) → ℝ}
    (hm₁ : Measurable h₁) (hm₂ : Measurable h₂) {C : ℝ} (hb₁ : ∀ Z, h₁ Z ∈ Icc 0 C)
    (hb₂ : ∀ Z, h₂ Z ∈ Icc 0 C) :
    ∫ z, |mdens (n := n) f h₁ z - mdens (n := n) f h₂ z| ∂(prodLaw f k) ≤
      ∫ Z, |h₁ Z - h₂ Z| ∂(prodLaw f (k + n)) := by
  have := restore_densMeas_isProb hf
  have hPn : IsProbabilityMeasure (prodLaw f n) := by unfold prodLaw; infer_instance
  have hPk : IsProbabilityMeasure (prodLaw f k) := by unfold prodLaw; infer_instance
  have hbd : ∀ (g : Config d (k + n) → ℝ), Measurable g → (∀ Z, g Z ∈ Icc 0 C) →
      Integrable (fun p : Config d k × Config d n => g (Fin.append p.1 p.2))
        ((prodLaw f k).prod (prodLaw f n)) := fun g hg hgb =>
    Integrable.of_bound (C := C) (hg.comp measurable_append).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgb _).1]; exact (hgb _).2)
  have hI₁ := hbd h₁ hm₁ hb₁
  have hI₂ := hbd h₂ hm₂ hb₂
  have hD : Integrable (fun p : Config d k × Config d n =>
      |h₁ (Fin.append p.1 p.2) - h₂ (Fin.append p.1 p.2)|) ((prodLaw f k).prod (prodLaw f n)) :=
    (hI₁.sub hI₂).abs
  rw [prodLaw_add hf k n, integral_map measurable_append.aemeasurable
      (show Measurable fun Z : Config d (k + n) => |h₁ Z - h₂ Z| from
        continuous_abs.measurable.comp (hm₁.sub hm₂)).aestronglyMeasurable, integral_prod _ hD]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
    hD.integral_prod_left (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hfib : ∀ (g : Config d (k + n) → ℝ), Measurable g → (∀ Z, g Z ∈ Icc 0 C) →
      Integrable (fun z' : Config d n => g (Fin.append z z')) (prodLaw f n) := fun g hg hgb =>
    Integrable.of_bound (C := C) (hg.comp (measurable_append.comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgb _).1]; exact (hgb _).2)
  rw [mdens, mdens, ← integral_sub (hfib h₁ hm₁ hb₁) (hfib h₂ hm₂ hb₂)]
  exact abs_integral_le_integral_abs

end Marginal

section Test

variable {α : Type*} [MeasurableSpace α]

theorem truncAt_facts {M x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) :
    0 ≤ truncAt M x ∧ truncAt M x ≤ M ∧ truncAt M x ≤ x := by
  unfold truncAt
  refine ⟨le_max_of_le_right (le_min hx hM), max_le (by linarith) (min_le_right _ _),
    max_le (by linarith) (min_le_left _ _)⟩

/-- **Unbounded test functions** (C5 energy, C9): `L¹`-closeness of `[0, C]`-valued densities
transfers to `∫ h ψ` for a nonnegative integrable `ψ`. -/
theorem exists_L1_close_integral_mul_le (ν : Measure α) [IsProbabilityMeasure ν] {ψ : α → ℝ}
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψm : Measurable ψ) (hψ : Integrable ψ ν) {C : ℝ} (hC : 0 ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ > 0, ∀ h₁ h₂ : α → ℝ, Measurable h₁ → Measurable h₂ → (∀ x, h₁ x ∈ Icc 0 C) →
      (∀ x, h₂ x ∈ Icc 0 C) → ∫ x, |h₁ x - h₂ x| ∂ν ≤ θ →
        ∫ x, h₁ x * ψ x ∂ν ≤ ∫ x, h₂ x * ψ x ∂ν + δ := by
  have hT := tendsto_integral_abs_sub_truncAt (μ := ν) hψ
  obtain ⟨M, hM⟩ := (hT.eventually (gt_mem_nhds (show (0 : ℝ) < δ / (2 * (C + 1)) by
    positivity))).exists
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨δ / (2 * (M + 1)), by positivity, fun h₁ h₂ hm₁ hm₂ hb₁ hb₂ hd => ?_⟩
  have hbd : ∀ (g : α → ℝ), Measurable g → (∀ x, g x ∈ Icc 0 C) →
      Integrable (fun x => g x * ψ x) ν := fun g hg hgb =>
    hψ.bdd_mul (c := C) hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgb x).1]; exact (hgb x).2)
  have hdm : Measurable fun x => |h₁ x - h₂ x| := continuous_abs.measurable.comp (hm₁.sub hm₂)
  have hdI : Integrable (fun x => |h₁ x - h₂ x|) ν := by
    refine Integrable.of_bound (C := C) hdm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    obtain ⟨a1, a2⟩ := hb₁ x
    obtain ⟨b1, b2⟩ := hb₂ x
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hrI : Integrable (fun x => |ψ x - truncAt M (ψ x)|) ν :=
    (hψ.sub (Integrable.of_bound (C := M) ((measurable_truncAt _).comp hψm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_truncAt_le hM0 _))).abs
  have hR : Integrable (fun x => h₂ x * ψ x + M * |h₁ x - h₂ x| + C * |ψ x - truncAt M (ψ x)|) ν :=
    ((hbd h₂ hm₂ hb₂).add (hdI.const_mul _)).add (hrI.const_mul _)
  calc ∫ x, h₁ x * ψ x ∂ν
      ≤ ∫ x, (h₂ x * ψ x + M * |h₁ x - h₂ x| + C * |ψ x - truncAt M (ψ x)|) ∂ν := by
        refine integral_mono (hbd h₁ hm₁ hb₁) hR fun x => ?_
        obtain ⟨t0, tM, tψ⟩ := truncAt_facts (x := ψ x) hM0 (hψ0 x)
        obtain ⟨a1, a2⟩ := hb₁ x
        obtain ⟨b1, b2⟩ := hb₂ x
        have hr : |ψ x - truncAt M (ψ x)| = ψ x - truncAt M (ψ x) := abs_of_nonneg (by linarith)
        have hab : h₁ x - h₂ x ≤ |h₁ x - h₂ x| := le_abs_self _
        rw [hr]
        nlinarith [mul_le_mul_of_nonneg_right hab t0, mul_le_mul_of_nonneg_left tM
          (abs_nonneg (h₁ x - h₂ x)), mul_le_mul_of_nonneg_left tψ b1,
          mul_le_mul_of_nonneg_right a2 (show 0 ≤ ψ x - truncAt M (ψ x) by linarith)]
    _ = ∫ x, h₂ x * ψ x ∂ν + M * ∫ x, |h₁ x - h₂ x| ∂ν +
          C * ∫ x, |ψ x - truncAt M (ψ x)| ∂ν := by
        have hA : Integrable (fun x => h₂ x * ψ x + M * |h₁ x - h₂ x|) ν :=
          (hbd h₂ hm₂ hb₂).add (hdI.const_mul _)
        have hB : Integrable (fun x => C * |ψ x - truncAt M (ψ x)|) ν := hrI.const_mul _
        have hB' : Integrable (fun x => (M : ℝ) * |h₁ x - h₂ x|) ν := hdI.const_mul _
        rw [integral_add hA hB, integral_add (hbd h₂ hm₂ hb₂) hB', integral_const_mul,
          integral_const_mul]
    _ ≤ ∫ x, h₂ x * ψ x ∂ν + δ := by
        have h1 : (M : ℝ) * ∫ x, |h₁ x - h₂ x| ∂ν ≤ δ / 2 := by
          calc (M : ℝ) * ∫ x, |h₁ x - h₂ x| ∂ν ≤ (M + 1) * (δ / (2 * (M + 1))) :=
                mul_le_mul (by linarith) hd (integral_nonneg fun x => abs_nonneg _) (by positivity)
            _ = δ / 2 := by field_simp
        have h2 : C * ∫ x, |ψ x - truncAt M (ψ x)| ∂ν ≤ δ / 2 := by
          calc C * ∫ x, |ψ x - truncAt M (ψ x)| ∂ν ≤ (C + 1) * (δ / (2 * (C + 1))) :=
                mul_le_mul (by linarith) hM.le (integral_nonneg fun x => abs_nonneg _) (by positivity)
            _ = δ / 2 := by field_simp
        linarith

end Test

section Link

variable {d : ℕ} {ι : Type*} [Fintype ι] {N : ℕ} {f : Phase d → ℝ} {ψ : ι → Phase d → ℝ}

omit [Fintype ι] in
theorem measurable_smOp [Fintype ι] (P : Measure (Config d N)) (hψm : ∀ j, Measurable (ψ j))
    (u : Config d N → ℝ) : Measurable (smOp f ψ P u) := by
  unfold smOp
  exact Finset.measurable_sum _ fun J _ => measurable_const.mul (measurable_prod_psi hψm J _)

omit [Fintype ι] in
theorem smOp_nonneg [Fintype ι] (P : Measure (Config d N)) (hf0 : ∀ z, 0 ≤ f z)
    (hψ0 : ∀ j z, 0 ≤ ψ j z) {u : Config d N → ℝ} (hu : ∀ Z, 0 ≤ u Z) (Z : Config d N) :
    0 ≤ smOp f ψ P u Z := by
  unfold smOp
  exact Finset.sum_nonneg fun J _ => mul_nonneg
    (integral_nonneg fun Z' => mul_nonneg (hu Z') (Finset.prod_nonneg fun i _ => hψ0 _ _))
    (Finset.prod_nonneg fun i _ => mul_nonneg (smCoef_nonneg hf0 hψ0 _) (hψ0 _ _))

/-- `smOp g ≤ C` almost everywhere for a `[0, C]`-valued `g`. -/
theorem ae_smOp_le (hf : IsProbDensity f) (hfm : Measurable f)
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) (hψ1 : ∀ z, ∑ j, ψ j z ≤ 1)
    (hψK : ∀ z, f z ≠ 0 → ∑ j, ψ j z = 1) {g : Config d N → ℝ} (hgm : Measurable g) {C : ℝ}
    (hb : ∀ Z, g Z ∈ Icc 0 C) :
    ∀ᵐ Z ∂(prodLaw f N), smOp f ψ (prodLaw f N) g Z ≤ C := by
  have := restore_densMeas_isProb hf
  have hP : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  filter_upwards [ae_sum_weights_eq_one (N := N) hf hfm hψm hψ0 hψ1 hψK] with Z hZ
  rw [← mul_one C, ← hZ, Finset.mul_sum]
  unfold smOp
  refine Finset.sum_le_sum fun J _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ =>
    mul_nonneg (smCoef_nonneg hf.1 hψ0 _) (hψ0 _ _))
  rw [← integral_const_mul]
  refine integral_mono (integrable_mul_prod_psi hψm hψ0 hψ1
      ((integrable_const C).mono hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb Z).1,
          abs_of_nonneg ((hb Z).1.trans (hb Z).2)]; exact (hb Z).2)) J)
    ((integrable_prod_psi hψm hψ0 hψ1 J).const_mul C) fun Z' => ?_
  exact mul_le_mul_of_nonneg_right (hb Z').2 (Finset.prod_nonneg fun i _ => hψ0 _ _)

/-- The smoothed law of `P = f^{⊗N}.withDensity g` is `f^{⊗N}.withDensity (S g)`. -/
theorem densLaw_smDens_withDensity (hf : IsProbDensity f) (hfm : Measurable f)
    (hψm : ∀ j, Measurable (ψ j)) (hψ0 : ∀ j z, 0 ≤ ψ j z) {g : Config d N → ℝ}
    (hgm : Measurable g) (hg0 : ∀ Z, 0 ≤ g Z) :
    densLaw (smDens f ψ ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))) =
      (prodLaw f N).withDensity fun Z => ENNReal.ofReal (smOp f ψ (prodLaw f N) g Z) := by
  have hw : ∀ J : Fin N → ι, smWt ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) ψ J =
      ∫ Z', g Z' * ∏ i, ψ (J i) (Z' i) ∂(prodLaw f N) := by
    intro J
    unfold smWt
    rw [integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    simp only [ENNReal.toReal_ofReal (hg0 Z), smul_eq_mul]
  have hpt : ∀ Z, smDens f ψ ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) Z =
      prodDens f N Z * smOp f ψ (prodLaw f N) g Z := by
    intro Z
    unfold smDens smOp prodDens
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hw J, ← mul_assoc, mul_comm (∏ i, f (Z i)), mul_assoc, ← Finset.prod_mul_distrib]
    congr 2
    funext i
    ring
  have hP0 : ∀ Z, 0 ≤ prodDens f N Z := fun Z => Finset.prod_nonneg fun i _ => hf.1 _
  have hPm : Measurable (prodDens f N) := by
    unfold prodDens; exact Finset.measurable_prod _ fun i _ => hfm.comp (measurable_pi_apply i)
  have hS0 := smOp_nonneg (prodLaw f N) hf.1 hψ0 hg0
  have hL : densLaw (smDens f ψ ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))) =
      (densLaw (prodDens f N)).withDensity
        fun Z => ENNReal.ofReal (smOp f ψ (prodLaw f N) g Z) := by
    rw [densLaw, densLaw, ← withDensity_mul _ hPm.ennreal_ofReal
      (measurable_smOp _ hψm g).ennreal_ofReal]
    congr 1
    funext Z
    rw [hpt, Pi.mul_apply, ENNReal.ofReal_mul (hP0 Z)]
  rw [hL, densLaw_prodDens hf.1 hfm N]

end Link

section Package

theorem isFiniteMeasure_withDensity_Icc {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {h : α → ℝ} {C : ℝ} (hb : ∀ x, h x ∈ Icc 0 C) :
    IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (h x)) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ∫⁻ _x, ENNReal.ofReal C ∂ν) ?_
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hb x).2))
  rw [lintegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- Entropy transfer: `θ` depends only on `C` and `δ`. -/
theorem exists_kl_close (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ > 0, ∀ {α : Type} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
      (h₁ h₂ : α → ℝ), Measurable h₁ → Measurable h₂ → (∀ x, h₁ x ∈ Icc 0 C) →
      (∀ x, h₂ x ∈ Icc 0 C) → ∫ x, |h₁ x - h₂ x| ∂ν ≤ θ →
        klDiv (ν.withDensity fun x => ENNReal.ofReal (h₁ x)) ν ≤
          klDiv (ν.withDensity fun x => ENNReal.ofReal (h₂ x)) ν + ENNReal.ofReal δ := by
  obtain ⟨K, hK, hFK⟩ := exists_approx_lipschitz continuous_klFun C (show 0 < δ / 2 by positivity)
  refine ⟨δ / (2 * (K + 1)), by positivity, fun {α} _ ν _ h₁ h₂ hm₁ hm₂ hb₁ hb₂ hd => ?_⟩
  have := isFiniteMeasure_withDensity_Icc ν hb₁
  have := isFiniteMeasure_withDensity_Icc ν hb₂
  rw [klDiv_withDensity_ofReal ν hm₁ fun x => (hb₁ x).1,
    klDiv_withDensity_ofReal ν hm₂ fun x => (hb₂ x).1]
  refine (lintegral_ofReal_comp_le ν (by positivity) hK hFK hm₁ hm₂ hb₁ hb₂).trans
    (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
  calc δ / 2 + K * ∫ x, |h₁ x - h₂ x| ∂ν ≤ δ / 2 + (K + 1) * (δ / (2 * (K + 1))) := by
        gcongr
        · linarith
    _ = δ := by field_simp; ring

theorem exists_pos_le_fin {L : ℕ} (θ : Fin L → ℝ) (hθ : ∀ l, 0 < θ l) :
    ∃ θ₀ > 0, ∀ l, θ₀ ≤ θ l := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun l => l.elim0⟩
  · obtain ⟨l₀, -, hl₀⟩ := Finset.exists_min_image Finset.univ θ
      ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    exact ⟨θ l₀, hθ l₀, fun l => hl₀ l (Finset.mem_univ l)⟩

variable {d N : ℕ} {f : Phase d → ℝ}

/-- **F16d package** (`sec:smoothing`): smoothing of a law in the agreed shape
`f^{⊗N}.withDensity g`, `0 ≤ g ≤ C`, symmetric with one-particle marginals `f`. -/
theorem exists_smoothed_law (hf : IsCcProbDensity f) {g : Config d N → ℝ} (hgm : Measurable g)
    {C : ℝ} (hb : ∀ Z, g Z ∈ Icc 0 C)
    (hμ : IsProbabilityMeasure ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)))
    (hsym : IsSymmetric ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)))
    (hmarg : ∀ i, ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)).map (fun Z => Z i) =
      densMeas f)
    {L : ℕ} (φ : Fin L → Config d N → ℝ) (hφ0 : ∀ l Z, 0 ≤ φ l Z) (hφm : ∀ l, Measurable (φ l))
    (hφi : ∀ l, Integrable (φ l) (prodLaw f N)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : Config d N → ℝ) (h : Config d N → ℝ),
      IsCcProbDensity q ∧ IsSymmetric (densLaw q) ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas f) ∧
      densLaw q = (prodLaw f N).withDensity (fun Z => ENNReal.ofReal (h Z)) ∧
      Measurable h ∧ (∀ Z, h Z ∈ Icc 0 C) ∧ ∫ Z, |h Z - g Z| ∂(prodLaw f N) ≤ δ ∧
      (∀ l, ∫ Z, h Z * φ l Z ∂(prodLaw f N) ≤ ∫ Z, g Z * φ l Z ∂(prodLaw f N) + δ ∧
        ∫ Z, g Z * φ l Z ∂(prodLaw f N) ≤ ∫ Z, h Z * φ l Z ∂(prodLaw f N) + δ) ∧
      (∀ k n (e : k + n = N),
        klDiv (marg k n (e ▸ densLaw q)) (prodLaw f k) ≤
          klDiv (marg k n (e ▸ ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))))
            (prodLaw f k) + ENNReal.ofReal δ ∧
        klDiv (marg k n (e ▸ ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z))))
            (prodLaw f k) ≤ klDiv (marg k n (e ▸ densLaw q)) (prodLaw f k) + ENNReal.ofReal δ) ∧
      klDiv (densLaw q) (prodLaw f N) ≤
        klDiv ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) (prodLaw f N) +
          ENNReal.ofReal δ ∧
      klDiv ((prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) (prodLaw f N) ≤
        klDiv (densLaw q) (prodLaw f N) + ENNReal.ofReal δ := by
  have hfP : IsProbDensity f := ⟨hf.2.2.1, hf.1.continuous.integrable_of_hasCompactSupport hf.2.1,
    hf.2.2.2⟩
  have hfm : Measurable f := hf.1.continuous.measurable
  have := restore_densMeas_isProb hfP
  have hP : IsProbabilityMeasure (prodLaw f N) := by unfold prodLaw; infer_instance
  have hC : 0 ≤ C := ((hb 0).1.trans (hb 0).2)
  -- tolerances
  have hT := fun l => exists_L1_close_integral_mul_le (prodLaw f N) (hφ0 l) (hφm l) (hφi l) hC hδ
  choose θT hθT hT' using hT
  obtain ⟨θ₁, hθ₁, hθ₁le⟩ := exists_pos_le_fin θT hθT
  obtain ⟨θ₂, hθ₂, hKL⟩ := exists_kl_close C hδ
  set θ := min (min θ₁ θ₂) δ with hθdef
  have hθ : 0 < θ := lt_min (lt_min hθ₁ hθ₂) hδ
  obtain ⟨ε, hε, hS⟩ := exists_scale_smOp_close hf (N := N)
    ((integrable_const C).mono hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun Z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb Z).1, abs_of_nonneg hC]
      exact (hb Z).2)) hθ
  obtain ⟨t, ψ, hψs, hψ0, hψK, hψ1, hψsupp⟩ := exists_smallPartition hf.2.1 hε
  have hψm : ∀ j, Measurable (ψ j) := fun j => (hψs j).continuous.measurable
  have hψK' : ∀ z, f z ≠ 0 → ∑ j, ψ j z = 1 := fun z hz => hψK z (subset_tsupport f hz)
  have hψx : ∀ j z, ψ j z ≠ 0 → dist z (j : Phase d) < ε := fun j z hz =>
    Metric.mem_ball.1 (hψsupp j (subset_tsupport _ hz))
  have hSg := hS ψ (fun j => (j : Phase d)) hψm hψ0 hψ1 hψK' hψx
  set μ := (prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z) with hμdef
  set q := smDens f ψ μ
  set h : Config d N → ℝ := fun Z => min (smOp f ψ (prodLaw f N) g Z) C with hhdef
  have hS0 := smOp_nonneg (prodLaw f N) hf.2.2.1 hψ0 (fun Z => (hb Z).1)
  have hhm : Measurable h := (measurable_smOp _ hψm g).min measurable_const
  have hhb : ∀ Z, h Z ∈ Icc 0 C := fun Z => ⟨le_min (hS0 Z) hC, min_le_right _ _⟩
  have hae := ae_smOp_le hfP hfm hψm hψ0 hψ1 hψK' hgm hb (N := N)
  have hlaw : densLaw q = (prodLaw f N).withDensity (fun Z => ENNReal.ofReal (h Z)) := by
    rw [densLaw_smDens_withDensity hfP hfm hψm hψ0 hgm fun Z => (hb Z).1]
    refine withDensity_congr_ae ?_
    filter_upwards [hae] with Z hZ
    simp only [h, min_eq_left hZ]
  have hd : ∫ Z, |h Z - g Z| ∂(prodLaw f N) ≤ θ := by
    refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun Z => abs_nonneg _)
      ?_ (Filter.Eventually.of_forall fun Z => ?_)) hSg
    · exact ((integrable_smOp (f := f) (P := prodLaw f N) hψm hψ0 hψ1 g).sub
        ((integrable_const C).mono hgm.aestronglyMeasurable (Filter.Eventually.of_forall
          fun Z => by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb Z).1, abs_of_nonneg hC]
            exact (hb Z).2))).abs
    · obtain ⟨b0, b1⟩ := hb Z
      simp only [h]
      rcases le_total (smOp f ψ (prodLaw f N) g Z) C with hc | hc
      · rw [min_eq_left hc]
      · rw [min_eq_right hc, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
  have hθle1 : θ ≤ θ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hθle2 : θ ≤ θ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hθle3 : θ ≤ δ := min_le_right _ _
  have hd' : ∫ Z, |g Z - h Z| ∂(prodLaw f N) ≤ θ := by
    simpa only [abs_sub_comm] using hd
  refine ⟨q, h, isCcProbDensity_smDens hf hψs hψ0 hψ1 hψK' hmarg, isSymmetric_smDens hfm hψm hsym,
    map_eval_densLaw_smDens hfm hf.2.2.1 hfP.2.1 hψm hψ0 hψ1 hψK' hmarg, hlaw, hhm, hhb,
    hd.trans hθle3, fun l => ⟨hT' l h g hhm hgm hhb hb (hd.trans (hθle1.trans (hθ₁le l))),
      hT' l g h hgm hhm hb hhb (hd'.trans (hθle1.trans (hθ₁le l)))⟩, fun k n e => ?_,
    ?_, ?_⟩
  · subst e
    rw [hlaw, marg_withDensity hfP hhm hhb, marg_withDensity hfP hgm hb]
    have hmd := integral_abs_mdens_sub_le (k := k) (n := n) hfP hhm hgm hhb hb
    have hmd' := integral_abs_mdens_sub_le (k := k) (n := n) hfP hgm hhm hb hhb
    have hP' : IsProbabilityMeasure (prodLaw f k) := by unfold prodLaw; infer_instance
    exact ⟨hKL (prodLaw f k) _ _ (measurable_mdens hhm hfP) (measurable_mdens hgm hfP)
        (mdens_mem_Icc hfP hhb) (mdens_mem_Icc hfP hb) ((hmd.trans hd).trans hθle2),
      hKL (prodLaw f k) _ _ (measurable_mdens hgm hfP) (measurable_mdens hhm hfP)
        (mdens_mem_Icc hfP hb) (mdens_mem_Icc hfP hhb) ((hmd'.trans hd').trans hθle2)⟩
  · rw [hlaw]
    exact hKL (prodLaw f N) h g hhm hgm hhb hb (hd.trans hθle2)
  · rw [hlaw]
    exact hKL (prodLaw f N) g h hgm hhm hb hhb (hd'.trans hθle2)

end Package

end KineticRiesz.Impl.LaneG.Failure
