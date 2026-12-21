module
public import KineticRiesz.Ext.KRT8.Response
public import KineticRiesz.Ext.KRT8.Limit
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.LaneE.BorelSpaceTagSpace
public import KineticRiesz.Frozen.LaneE.SecondCountableTagSpace
public import KineticRiesz.Frozen.LaneE.StandardBorelTagSpace
public import KineticRiesz.Frozen.LaneE.Hq

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.T8

open KineticRiesz.Fluct

/-- The T4 clause of the frozen tagged statement from converging linear responses.
The coefficient may depend on all initial labels. -/
theorem tagged_of_linear_limit {d k m : ℕ} {q : ℝ} {T : ℝ≥0}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z0 : Ω → Fin k → Phase d} {ζ : Ω → C(Icc (0:ℝ) T, Hq d q)}
    {ab : Ω → Fin k → TagSpace d T m}
    (hZ : AEMeasurable Z0 P) (hζ : AEMeasurable ζ P) (hind : IndepFun ζ Z0 P)
    (hg : IsGaussian (P.map ζ))
    (hm : ∀ L : StrongDual ℝ C(Icc (0:ℝ) T, Hq d q), ∫ x, L x ∂P.map ζ = 0)
    (G : ℕ → (Fin k → Phase d) → C(Icc (0:ℝ) T, Hq d q) →L[ℝ] (Fin k → TagSpace d T m))
    (hG : ∀ n, Measurable (fun p : (Fin k → Phase d) × C(Icc (0:ℝ) T, Hq d q) =>
      G n p.1 p.2))
    (ht : TendstoInMeasure P (fun n ω => G n (Z0 ω) (ζ ω)) atTop ab) :
    ∀ᵐ ω ∂P, IsGaussian (condDistrib ab Z0 P (Z0 ω)) ∧
      ∀ L : StrongDual ℝ (Fin k → TagSpace d T m), ∫ x, L x ∂(condDistrib ab Z0 P (Z0 ω)) = 0 := by
  have hx : ∀ n, AEMeasurable (fun ω => G n (Z0 ω) (ζ ω)) P :=
    fun n => (hG n).comp_aemeasurable (hZ.prodMk hζ)
  exact condGaussian_limit hZ hx (ht.aemeasurable hx) ht
    (fun n => condGaussian_linear hZ hζ hind (G n) (hG n) hg hm)

#check tagged_of_linear_limit
#print axioms tagged_of_linear_limit
end KineticRiesz.Pro.T8
