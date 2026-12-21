module
public import Mathlib.Probability.Kernel.Composition.Prod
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

omit [NormedSpace ℝ E] [BorelSpace E] in
/-- Condition a measurable response on its label when the field is independent of the label.
The field's measurable space need not be standard Borel. -/
theorem condDistrib_indep_response {F : Type*} [MeasurableSpace F]
    {U : Ω → F} (hZ : AEMeasurable Z P) (hU : AEMeasurable U P) (hind : IndepFun U Z P)
    {G : A × F → E} (hG : Measurable G) :
    ∀ᵐ ω ∂P, condDistrib (fun ω => G (Z ω,U ω)) Z P (Z ω) =
      (P.map U).map (fun u => G (Z ω,u)) := by
  have : IsProbabilityMeasure (P.map U) := by
    constructor
    rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, preimage_univ, measure_univ]
  let κ : Kernel A E := (Kernel.id.prod (Kernel.const A (P.map U))).map G
  have hk (a : A) : κ a = (P.map U).map (fun u => G (a,u)) := by
    unfold κ
    rw [Kernel.map_apply _ hG, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hG measurable_prodMk_left]
    rfl
  have he : condDistrib (fun ω => G (Z ω,U ω)) Z P =ᵐ[P.map Z] κ := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hZ
      (hG.comp_aemeasurable (hZ.prodMk hU)) ?_
    let R (q : A × F) := (q.1, G q)
    have hr : Measurable R := measurable_fst.prodMk hG
    have hpair : P.map (fun ω => (Z ω, G (Z ω,U ω))) =
        ((P.map Z).prod (P.map U)).map R := by
      rw [← IndepFun.map_prod_eq_prod_map_map hZ hU hind.symm,
        AEMeasurable.map_map_of_aemeasurable hr.aemeasurable (hZ.prodMk hU)]
      rfl
    refine hpair.trans ?_
    ext s hs
    rw [Measure.map_apply hr hs, Measure.prod_apply (hr hs), Measure.compProd_apply hs]
    refine lintegral_congr fun a => ?_
    have hga : Measurable (fun u => G (a,u)) := hG.comp measurable_prodMk_left
    simp only [hk a]
    exact (Measure.map_apply (μ := P.map U) hga (measurable_prodMk_left (x := a) hs)).symm
  filter_upwards [ae_of_ae_map hZ he] with ω hω
  exact hω.trans (hk _)

omit [BorelSpace E] in
/-- Fixed-label Gaussianity suffices, even when the label-dependent linear maps are not
given as a measurable family in operator norm. -/
theorem condGaussian_response {F : Type*} [MeasurableSpace F]
    {U : Ω → F} (hZ : AEMeasurable Z P) (hU : AEMeasurable U P) (hind : IndepFun U Z P)
    {G : A × F → E} (hG : Measurable G)
    (hg : ∀ a, IsGaussian ((P.map U).map (fun u => G (a,u))) ∧
      ∀ L : StrongDual ℝ E, ∫ x, L x ∂((P.map U).map (fun u => G (a,u))) = 0) :
    let Y := fun ω => G (Z ω,U ω)
    ∀ᵐ ω ∂P, IsGaussian (condDistrib Y Z P (Z ω)) ∧
      ∀ L : StrongDual ℝ E, ∫ x, L x ∂(condDistrib Y Z P (Z ω)) = 0 := by
  dsimp only
  filter_upwards [condDistrib_indep_response hZ hU hind hG] with ω hω
  rw [hω]
  exact hg _

/-- The linear-response case. Measurability of the joint evaluation suffices. -/
theorem condGaussian_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {U : Ω → F} (hZ : AEMeasurable Z P)
    (hU : AEMeasurable U P) (hind : IndepFun U Z P) (G : A → F →L[ℝ] E)
    (hG : Measurable (fun q : A × F => G q.1 q.2)) (hg : IsGaussian (P.map U))
    (hm : ∀ L : StrongDual ℝ F, ∫ x, L x ∂P.map U = 0) :
    let Y := fun ω => G (Z ω) (U ω)
    ∀ᵐ ω ∂P, IsGaussian (condDistrib Y Z P (Z ω)) ∧
      ∀ L : StrongDual ℝ E, ∫ x, L x ∂(condDistrib Y Z P (Z ω)) = 0 := by
  refine condGaussian_response hZ hU hind hG fun a =>
    ⟨isGaussian_map_of_measurable (L := G a) (G a).continuous.measurable, ?_⟩
  intro L
  rw [integral_map (G a).continuous.aemeasurable L.continuous.aestronglyMeasurable]
  exact hm (L.comp (G a))

#check condGaussian_response
#check condGaussian_linear
#print axioms condGaussian_response
#print axioms condGaussian_linear
end KineticRiesz.Pro.T8
