module

public import KineticRiesz.LaneG.FailureAssemblyChain
public import KineticRiesz.LaneG.FailureAssemblyEnergy

/-!
# th:failure, F20-main: the per-`N` witness (part A of the assembly)

For one `N`, given the law `P₀` of I3-S shape (bounded density `g ≤ C` w.r.t. `fc^{⊗N}`), symmetric,
with the eq:dom domination `(1-γ) P₀₁ ≤ fc`, the restored rescaled law
`R = restoreQ h1 (D♯fc) ((1-γ)•D♯P₀) γ` (PRD-41 option (a)) is smoothed (F16d via `smooth_for_N`)
into a `C_c^∞` symmetric density `q` with marginals `D♯fc`, whose energy error, C9 test, marginal
KL and full KL are within `δ` of those of `R`.

* `integrable_energy_of_lintegral_ne_top`, `eventually_integrable_energy`: the energy integrability
  input of `smooth_for_N`, eventually in `N` (from F18b's `tendsto_energy_prodLaw`);
* `witness_for_N`.

Proof-internal helpers for th:failure (F20-main); unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.LaneF
open scoped ENNReal NNReal

variable {d : ℕ}

theorem integrable_energy_of_lintegral_ne_top {s E : ℝ} {N : ℕ} {μ : Measure (Config d N)}
    (h : ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - E| ∂μ ≠ ⊤) :
    Integrable (fun Z : Config d N => |particleEnergy s Z - E|) μ := by
  have hm : Measurable fun Z : Config d N => particleEnergy s Z - E :=
    (measurable_particleEnergy s).sub_const E
  refine ⟨(continuous_abs.measurable.comp hm).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun Z => abs_nonneg _)]
  exact lt_top_iff_ne_top.2 h

/-- Energy integrability under `f^{⊗N}`, eventually in `N`, for a `C_c` probability density. -/
theorem eventually_integrable_energy {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f : Phase d → ℝ} (hf : IsCcProbDensity f) :
    ∀ᶠ N : ℕ in atTop,
      Integrable (fun Z : Config d N => |particleEnergy s Z - vlasovEnergy s f|) (prodLaw f N) := by
  have hfc : Continuous f := hf.1.continuous
  obtain ⟨Mρ, hMρ, hρ⟩ := spatialDensityL_bdd_of_cc hfc hf.2.1
  have ht := (tendsto_energy_prodLaw hs (isProbDensity_of_isCcProbDensity hf) hfc.measurable hMρ
    (ae_of_all _ hρ) (kineticPart_ne_top_of_cc hfc hf.2.1)
    (logMoment_ne_top_of_cc hfc hf.2.1 hf.2.2.1)).2
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from one_pos))] with N hN
  exact integrable_energy_of_lintegral_ne_top (ne_top_of_lt (hN.trans ENNReal.one_lt_top))

/-- F20-main per-`N` witness: smoothing of the restored rescaled law. -/
theorem witness_for_N {s : ℝ} (hs0 : 0 ≤ s) {a : ℝ} (ha : 0 < a) {fc : Phase d → ℝ}
    (hfc : IsCcProbDensity fc) {N : ℕ} (h1 : 1 ≤ N) {P₀ : Measure (Config d N)}
    [IsProbabilityMeasure P₀] (hsym : IsSymmetric P₀) {g : Config d N → ℝ} (hgm : Measurable g)
    {C : ℝ} (hgC : ∀ Z, g Z ∈ Icc 0 C)
    (hP₀ : P₀ = (prodLaw fc N).withDensity fun Z => ENNReal.ofReal (g Z))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdom : (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc)
    (hEi : Integrable (fun Z : Config d N =>
      |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|)
      (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N))
    {φ₀ : Pos d → ℝ} (hφc : Continuous φ₀) (hφb : ∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Config d N → ℝ,
      IsCcProbDensity q ∧ IsSymmetric (densLaw q) ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas (pushDens (phaseScale d ha.ne' ha.ne') fc)) ∧
      IsProbabilityMeasure (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
        (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ) ∧
      ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|
          ∂(densLaw q) ≤
        ∫⁻ Z, ENNReal.ofReal
            |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|
          ∂(restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ) + ENNReal.ofReal δ ∧
      ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z) ∂(densLaw q) ≤
        ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z)
          ∂(restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ) + ENNReal.ofReal δ ∧
      (∀ k n (e : k + n = N),
        InformationTheory.klDiv (marg k n (e ▸ densLaw q))
            (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) ≤
          InformationTheory.klDiv (marg k n (e ▸ restoreQ h1
              (pushDens (phaseScale d ha.ne' ha.ne') fc)
              (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ))
            (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) + ENNReal.ofReal δ ∧
        InformationTheory.klDiv (marg k n (e ▸ restoreQ h1
              (pushDens (phaseScale d ha.ne' ha.ne') fc)
              (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ))
            (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) ≤
          InformationTheory.klDiv (marg k n (e ▸ densLaw q))
            (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) + ENNReal.ofReal δ) ∧
      InformationTheory.klDiv (densLaw q) (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
        InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ)
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) + ENNReal.ofReal δ ∧
      InformationTheory.klDiv (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
            (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ)
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
        InformationTheory.klDiv (densLaw q) (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) +
          ENNReal.ofReal δ := by
  obtain ⟨gR, hgRm, hgRC, hR, hRprob, hRsym, hRmarg⟩ :=
    restored_shape ha hfc h1 hsym hgm hgC hP₀ hγ0 hγ1 hdom
  have hφc' : Continuous fun x : Pos d => φ₀ (a⁻¹ • x) := hφc.comp (continuous_const_smul _)
  obtain ⟨q, hq, hqsym, hqmarg, hE, hT, hK, hF1, hF2⟩ :=
    smooth_for_N hs0 (isCcProbDensity_f₀ ha hfc) h1 hgRm hgRC hRprob hRsym hRmarg _ hEi hφc'
      (fun x => hφb _) hδ
  rw [← hR] at hRprob hE hT hK hF1 hF2
  exact ⟨q, hq, hqsym, hqmarg, hRprob, hE, hT, hK, hF1, hF2⟩

end KineticRiesz.Impl.LaneG.Failure
