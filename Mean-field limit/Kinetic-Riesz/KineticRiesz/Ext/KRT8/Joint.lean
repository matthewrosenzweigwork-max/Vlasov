module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Kernel.CondDistrib

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.T8

variable {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [StandardBorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → A}

/- Projection of a conditional law, evaluated at the original random label. -/
omit [BorelSpace E] [NormedSpace ℝ E] in
theorem project {F : Type*} [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]
    (hZ : AEMeasurable Z P) {Q : Ω → F} (hQ : AEMeasurable Q P)
    {f : F → E} (hf : Measurable f) :
    ∀ᵐ ω ∂P, condDistrib (f ∘ Q) Z P (Z ω) = (condDistrib Q Z P (Z ω)).map f := by
  filter_upwards [ae_of_ae_map hZ (condDistrib_comp hZ hQ hf)] with ω he
  exact he.trans (Kernel.map_apply _ hf _)

/- A joint conditional law synchronizes the countably many marginals with the limiting
variable. Convergence is a single measurable event in the space of sequences and limits. -/
omit [NormedSpace ℝ E] in
theorem conditional_subsequence [SecondCountableTopology E]
    {X : ℕ → Ω → E} {Y : Ω → E} (hZ : AEMeasurable Z P)
    (hX : ∀ n, AEMeasurable (X n) P) (hY : AEMeasurable Y P)
    (ht : TendstoInMeasure P X atTop Y) :
    ∃ j : ℕ → ℕ, ∀ᵐ ω ∂P, ∃ μ : Measure ((ℕ → E) × E), IsProbabilityMeasure μ ∧
      (∀ n, condDistrib (X (j n)) Z P (Z ω) = μ.map (fun q => q.1 n)) ∧
      condDistrib Y Z P (Z ω) = μ.map Prod.snd ∧
      ∀ᵐ q ∂μ, Tendsto (fun n => q.1 n) atTop (𝓝 q.2) := by
  obtain ⟨j, _, hj⟩ := ht.exists_seq_tendsto_ae
  let Q (ω : Ω) : (ℕ → E) × E := (fun n => X (j n) ω, Y ω)
  have hQ : AEMeasurable Q P := (AEMeasurable.of_eval fun n => hX (j n)).prodMk hY
  let κ := condDistrib Q Z P
  have hm (n : ℕ) : Measurable fun q : (ℕ → E) × E => q.1 n :=
    (measurable_pi_apply n).comp measurable_fst
  have hc : ∀ᵐ q ∂(P.map Q), Tendsto (fun n => q.1 n) atTop (𝓝 q.2) :=
    (ae_map_iff hQ (measurableSet_tendsto_fun hm measurable_snd)).mpr hj
  rw [← condDistrib_comp_map hZ hQ] at hc
  have h₁ : ∀ n : ℕ, ∀ᵐ ω ∂P,
      condDistrib (X (j n)) Z P (Z ω) = (κ (Z ω)).map (fun q => q.1 n) :=
    fun n => project hZ hQ (hm n)
  have h₂ : ∀ᵐ ω ∂P, condDistrib Y Z P (Z ω) = (κ (Z ω)).map Prod.snd :=
    project hZ hQ measurable_snd
  refine ⟨j, ?_⟩
  filter_upwards [ae_all_iff.mpr h₁, h₂, ae_of_ae_map hZ (Measure.ae_ae_of_ae_comp hc)]
    with ω hω hy hl
  exact ⟨κ (Z ω), inferInstance, hω, hy, hl⟩

#print axioms conditional_subsequence
end KineticRiesz.Pro.T8
