module

public import KineticRiesz.Impl.LaneA.ThClassKernelMoment

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace KineticRiesz.Pro.Class

theorem centered_measurable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {J : E → E → F} (hJ : Measurable (Function.uncurry J)) (μ : Measure E)
    [SFinite μ] {n : ℕ} (i j : Fin n) :
    Measurable (fun Z : Fin n → E => J (Z i) (Z j) - ∫ y, J (Z i) y ∂μ) := by
  have h1 : Measurable (fun Z : Fin n → E => J (Z i) (Z j)) :=
    hJ.comp (show Measurable (fun Z : Fin n → E => (Z i, Z j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have h2 : Measurable (fun z => ∫ y, J z y ∂μ) := hJ.stronglyMeasurable.integral_prod_right'.measurable
  exact h1.sub (h2.comp (measurable_pi_apply i))

end KineticRiesz.Pro.Class
