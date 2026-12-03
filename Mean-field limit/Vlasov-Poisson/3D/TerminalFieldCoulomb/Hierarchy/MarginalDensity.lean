import Mathlib
import TerminalFieldCoulomb.Hierarchy.NoiseIndep
import TerminalFieldCoulomb.Hierarchy.FlowMeasurable

/-!
# Marginal densities of an additive-noise SDE from the transported density
(supporting estimate `hier_smooth_regularity`, G_N existence; manuscript the corresponding source passage)

Source (the corresponding source passage): "The density given the noise history is the transported initial density."  The
marginal density at time `t` is its average over the noise,
`G(t, z) = E_W[G₀(Ψ^W_t z)]`.

General HRS layer.  For a Lipschitz drift `b`, a Brownian filtration, an `ℱ₀`-measurable launch
`Y₀` with density `G₀` relative to a σ-finite measure `μ`, and the global strong solution `Y`: if
for every `ω` the time-`t` path map `y₀ ↦ Φ^{W(ω)}_t y₀` (`HRS.picardLim`) has a `μ`-preserving
homeomorphic inverse `Ψ ω`, then for every bounded measurable `h`
`E h(Y_t) = ∫ G(t, z) h(z) dμ(z)` with `G(t, z) = ∫ G₀(Ψ ω z) dP(ω)`
(`integral_comp_eq_integral_avgDensity`).  The ingredients are `indep_noiseSigma` (the launch is
independent of the whole noise path), joint measurability of the flow and of its inverse, the
change of variables at fixed noise, and Fubini.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- **Integration against an independent coordinate.**  If `X ⫫ Y₀` and `F` is bounded and
measurable, then `E F(X, Y₀) = ∫ ∫ F(X ω, y) d(Law Y₀)(y) dP(ω)`. -/
theorem integral_indep_comp {Ω Θ E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Θ]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Θ} (hX : Measurable X)
    {Y₀ : Ω → E} (hY₀ : Measurable Y₀) (hind : IndepFun X Y₀ P)
    {F : Θ × E → ℝ} (hF : Measurable F) {c : ℝ} (hc : ∀ p, |F p| ≤ c) :
    ∫ ω, F (X ω, Y₀ ω) ∂P = ∫ ω, ∫ y, F (X ω, y) ∂(P.map Y₀) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY₀.aemeasurable).1 hind
  have hFint : Integrable F ((P.map X).prod (P.map Y₀)) := by
    refine Integrable.of_bound hF.aestronglyMeasurable c ?_
    exact Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hc p
  rw [← integral_map (f := F) (hX.prodMk hY₀).aemeasurable hF.aestronglyMeasurable, hmap,
    integral_prod F hFint]
  have hinner : StronglyMeasurable (fun θ => ∫ y, F (θ, y) ∂(P.map Y₀)) :=
    StronglyMeasurable.integral_prod_right (f := fun θ y => F (θ, y)) hF.stronglyMeasurable
  exact integral_map hX.aemeasurable hinner.aestronglyMeasurable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ι → ℝ}

/-- The global strong solution is, a.s., the Picard path solution from `Y₀` driven by `W(ω)`. -/
theorem ae_eq_picardLim (hW : HRS.IsBrownianFiltration P ℱ W) {b : ℝ → E → E}
    (hb : HRS.IsLipschitzDrift b) {σ : ι → E} {Y₀ : Ω → E} {Y : ℝ → Ω → E}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ (fun _ => ⊤) Y) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, Y t ω = HRS.picardLim b σ (fun s => W s ω) (Y₀ ω) t := by
  filter_upwards [hY.isPathSolution] with ω hω
  exact HRS.ode_additive_unique univ isOpen_univ b hb.toLoc σ _ (hW.cont ω) (Y₀ ω) hω
    (HRS.isPathSolution_picardLim b hb σ (hW.cont ω) (hW.zero ω) (Y₀ ω))
    (fun _ _ _ => mem_univ _) (fun _ _ _ => mem_univ _) t ht (by simp)

/-- **Marginal density = noise average of the transported density** (the corresponding source passage, general HRS layer).
Hypotheses: Brownian filtration; Lipschitz drift; `ℱ₀`-measurable launch with
`Law(Y₀) = G₀ μ`; global strong solution `Y`; for every `ω`, a `μ`-preserving homeomorphism
`Ψ ω` left-inverse to the time-`t` path map.  Conclusion: for bounded measurable `h`,
`E h(Y_t) = ∫ (∫ G₀(Ψ ω z) dP(ω)) h(z) dμ(z)`, and `(ω, z) ↦ Ψ ω z` is jointly measurable. -/
theorem integral_comp_eq_integral_avgDensity [IsProbabilityMeasure P]
    (hW : HRS.IsBrownianFiltration P ℱ W) {b : ℝ → E → E} (hb : HRS.IsLipschitzDrift b)
    {σ : ι → E} {Y₀ : Ω → E} (hY₀ : Measurable[ℱ 0] Y₀) {Y : ℝ → Ω → E}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ (fun _ => ⊤) Y)
    {μ : Measure E} [SigmaFinite μ] {G₀ : E → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = μ.withDensity fun y => ENNReal.ofReal (G₀ y))
    {t : ℝ} (ht : 0 ≤ t) (Ψ : Ω → E ≃ₜ E)
    (hΨ : ∀ ω y, Ψ ω (HRS.picardLim b σ (fun s => W s ω) y t) = y)
    (hΨμ : ∀ ω, MeasurePreserving (Ψ ω) μ μ)
    {h : E → ℝ} (hh : Measurable h) {c : ℝ} (hc : ∀ y, |h y| ≤ c) :
    ∫ ω, h (Y t ω) ∂P = ∫ z, (∫ ω, G₀ (Ψ ω z) ∂P) * h z ∂μ := by
  set Φ : Ω → E → E := fun ω y => HRS.picardLim b σ (fun s => W s ω) y t with hΦ
  have hY₀m : Measurable Y₀ := hY₀.mono (ℱ.le 0) le_rfl
  -- step 1: pathwise identification
  rw [integral_congr_ae (g := fun ω => h (Φ ω (Y₀ ω)))
    ((ae_eq_picardLim hW hb hY ht).mono fun ω hω => by simp only [hω, hΦ])]
  -- step 2: independence of the launch from the (continuous) noise path
  let X : Ω → {w : ℝ≥0 → ι → ℝ // Continuous w} := fun ω => ⟨fun s => W s ω, hW.cont ω⟩
  have hXm' : Measurable[noiseSigma W] X := by
    have hf : Measurable[noiseSigma W] (fun ω s => W s ω) :=
      @Measurable.of_eval _ _ _ (noiseSigma W) _ _ fun s => measurable_noise_noiseSigma s
    exact @Measurable.subtype_mk Ω _ (noiseSigma W) _ _ _ hf (fun ω => hW.cont ω)
  have hXm : Measurable X := hXm'.mono (noiseSigma_le hW) le_rfl
  have hΦX := measurable_picardLim_uncurry (Θ := {w : ℝ≥0 → ι → ℝ // Continuous w}) b hb σ
    (w := fun w => w.1) (fun w => w.2)
    (fun s => (measurable_pi_apply s).comp measurable_subtype_coe) t
  have hind : IndepFun X Y₀ P :=
    (IndepFun_iff_Indep X Y₀ P).2 (indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (indep_noiseSigma hW) hXm'.comap_le) hY₀.comap_le)
  have h2 : ∫ ω, h (Φ ω (Y₀ ω)) ∂P =
      ∫ ω, ∫ y, h (Φ ω y) ∂(P.map Y₀) ∂P :=
    integral_indep_comp hXm hY₀m hind
      (F := fun p => h (HRS.picardLim b σ p.1.1 p.2 t)) (hh.comp hΦX) (c := c) (fun p => hc _)
  rw [h2]
  -- step 3: density of the launch and change of variables at fixed noise
  have hG₀int : Integrable G₀ μ := by
    have hP : (μ.withDensity fun y => ENNReal.ofReal (G₀ y)) univ = 1 := by
      rw [← hlaw, Measure.map_apply hY₀m MeasurableSet.univ]; simp
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hP
    refine ⟨hG₀m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG₀0), hP]
    exact ENNReal.one_lt_top
  have hΦΨ : ∀ ω z, Φ ω (Ψ ω z) = z := fun ω z =>
    (Ψ ω).injective (by rw [hΨ ω (Ψ ω z)])
  have h3 : ∀ ω, ∫ y, h (Φ ω y) ∂(P.map Y₀) = ∫ z, G₀ (Ψ ω z) * h z ∂μ := by
    intro ω
    rw [hlaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hG₀0 _), smul_eq_mul]
    rw [← (hΨμ ω).integral_comp (Ψ ω).measurableEmbedding]
    simp only [hΦΨ]
  simp only [h3]
  -- step 4: Fubini
  have hΦm : Measurable (uncurry Φ) :=
    measurable_picardLim_uncurry b hb σ (fun ω => hW.cont ω)
      (fun s => (hW.adapted s).mono (ℱ.le _) le_rfl) t
  have hΨm : Measurable (fun p : Ω × E => Ψ p.1 p.2) :=
    measurable_uncurry_inverse (Φ := Φ) (Ψ := fun ω => Ψ ω) hΦm
      (fun ω => (Ψ ω).symm.continuous.congr fun y => by
        rw [← (Ψ ω).symm_apply_apply (Φ ω y), hΨ]) (fun ω => (Ψ ω).continuous) hΦΨ hΨ
  have hGint : Integrable (fun p : Ω × E => G₀ (Ψ p.1 p.2)) (P.prod μ) := by
    rw [integrable_prod_iff ((hG₀m.comp hΨm).aestronglyMeasurable (f := fun p : Ω × E => G₀ (Ψ p.1 p.2)))]
    have hω : ∀ ω, Integrable (fun z => G₀ (Ψ ω z)) μ := fun ω =>
      (hΨμ ω).integrable_comp_emb (Ψ ω).measurableEmbedding |>.2 hG₀int
    refine ⟨Eventually.of_forall hω, ?_⟩
    have : ∀ ω, ∫ z, ‖G₀ (Ψ ω z)‖ ∂μ = ∫ y, G₀ y ∂μ := fun ω => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (hG₀0 _)]
      exact (hΨμ ω).integral_comp (Ψ ω).measurableEmbedding G₀
    simp only [this]
    exact integrable_const _
  have hint : Integrable (uncurry fun ω z => G₀ (Ψ ω z) * h z) (P.prod μ) := by
    exact hGint.mul_bdd (g := fun p : Ω × E => h p.2)
      (hh.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hc _)
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact integral_mul_const (h z) _

end TerminalFieldCoulomb.Hierarchy
