module
public import KineticRiesz.Pro.MainCProj
public import KineticRiesz.Pro.MainCPull

/-! Transfer of the projection and local regularity from characteristic
coordinates back to the Eulerian variables. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {τ t : ℝ} {U : ℝ × E × E → ℝ} {C : ℝ}
    {μ : Measure E} [IsProbabilityMeasure μ]

theorem recenter_map {ν : Measure E} {p : E → E} (hp : MeasurePreserving p μ ν)
    {V : E × E → ℝ} (hm : Measurable V) (x y : E) :
    recenter μ (fun z w => V (p z,p w)) x y =
    recenter ν (fun z w => V (z,w)) (p x) (p y) := by
  have h1 (a : E) : (∫ z, V (p z,a) ∂μ) = ∫ z, V (z,a) ∂ν := by
    rw [← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable
      (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).symm
  have h2 (a : E) : (∫ z, V (a,p z) ∂μ) = ∫ z, V (a,z) ∂ν := by
    rw [← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
  have : IsProbabilityMeasure ν := by
    constructor
    rw [← hp.map_eq, Measure.map_apply hp.measurable MeasurableSet.univ]
    simp
  have h3 : (∫ z, ∫ w, V (p z,p w) ∂μ ∂μ) = ∫ z, ∫ w, V (z,w) ∂ν ∂ν := by
    simp_rw [h2]
    let V' := fun z => ∫ w, V (z,w) ∂ν
    have hm' : StronglyMeasurable V' := hm.stronglyMeasurable.integral_prod_right'
    change (∫ z, V' (p z) ∂μ) = ∫ z, V' z ∂ν
    rw [← hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable hm'.aestronglyMeasurable).symm
  unfold recenter
  rw [h1,h2,h3]

section normed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : ℝ × X × X → ℝ} {Φ : ℝ → X → X}

theorem pair_lip_of_pull {W : ℝ × X → X} (hW : LocallyLipschitz W)
    (hinv : ∀ u ∈ Icc (0:ℝ) τ, ∀ z, Φ u (W (u,z)) = z)
    (h : PairBound τ (along Φ V) C) :
    LocallyLipschitzOn (Icc (0:ℝ) τ ×ˢ univ) V := by
  let J := fun p : ℝ × X × X => (p.1, W (p.1,p.2.1), W (p.1,p.2.2))
  have h1 : ContDiff ℝ 1 (fun p : ℝ × X × X => p.1) := by fun_prop
  have h2 : ContDiff ℝ 1 (fun p : ℝ × X × X => (p.1,p.2.1)) := by fun_prop
  have h3 : ContDiff ℝ 1 (fun p : ℝ × X × X => (p.1,p.2.2)) := by fun_prop
  have hJ : LocallyLipschitz J := h1.locallyLipschitz.prodMk
    ((hW.comp h2.locallyLipschitz).prodMk (hW.comp h3.locallyLipschitz))
  intro p hp
  let S := Icc (0:ℝ) τ ×ˢ (univ : Set (X × X))
  obtain ⟨L,U,hU,hL⟩ := hJ p
  have hC := h.1
  refine ⟨⟨C * ((L:ℝ)+L), by positivity⟩, U ∩ S,
    inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hj := hL.dist_le_mul x hx.1 y hy.1
  have hmain := h.2.2 x.1 hx.2.1 y.1 hy.2.1 (J x).2 (J y).2
  have hdist : |x.1-y.1| + dist (J x).2 (J y).2 ≤ ((L:ℝ)+L) * dist x y := by
    rw [add_mul, ← Real.dist_eq]
    rw [Prod.dist_eq (x := J x)] at hj
    exact add_le_add ((le_max_left _ _).trans hj) ((le_max_right _ _).trans hj)
  have hfin := hmain.trans (mul_le_mul_of_nonneg_left hdist hC)
  simp only [along,J,hinv _ hx.2.1,hinv _ hy.2.1, ← mul_assoc] at hfin
  rw [Real.dist_eq]
  exact hfin

end normed
#print axioms recenter_map
#print axioms pair_lip_of_pull
end KineticRiesz.Pro.MainC
