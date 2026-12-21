module
public import KineticRiesz.Ext.KRTagged.WindowFTC
public import KineticRiesz.Ext.KRTagged.Compensate
public import KineticRiesz.Ext.SF14.Window
public import KineticRiesz.Impl.LaneC.LemFieldderHit
public import KineticRiesz.Impl.LaneC.LemFieldderKsharp
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Interval NNReal ENNReal
namespace KineticRiesz.Pro.Tagged.Material
open KineticRiesz.Pro.SF KineticRiesz.Fluct
variable {d : ℕ}

theorem diff_integral {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [BorelSpace Ω] [SecondCountableTopology Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → E → V} (hg : Continuous (Function.uncurry g))
    {M : ℝ} (hb : ∀ᵐ u ∂μ, ∀ z, ‖g u z‖ ≤ M)
    {L : ℝ≥0} (hl : ∀ᵐ u ∂μ, LipschitzWith L (g u))
    (hd : ∀ u, Differentiable ℝ (g u)) :
    Differentiable ℝ (fun x => ∫ u, g u x ∂μ) ∧
      (∀ x, ‖fderiv ℝ (fun y => ∫ u, g u y ∂μ) x‖ ≤ L * μ.real univ) := by
  have hmg (x) : AEStronglyMeasurable (fun u => g u x) μ :=
    (hg.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hi (x) : Integrable (fun u => g u x) μ :=
    Integrable.of_bound (hmg x) M (hb.mono fun _ h => h x)
  have hm (x) : AEStronglyMeasurable (fun u => fderiv ℝ (g u) x) μ :=
    ((measurable_fderiv_with_param ℝ (f := g) hg).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hder (x) : HasFDerivAt (fun y => ∫ u, g u y ∂μ)
      (∫ u, fderiv ℝ (g u) x ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
      (F := fun y u => g u y) (F' := fun y u => fderiv ℝ (g u) y)
      (x₀ := x) (bound := fun _ => (L:ℝ)) (s := univ) univ_mem
      (Eventually.of_forall hmg) (hi x) (hm x)
      (hl.mono fun _ hu y _ => norm_fderiv_le_of_lipschitz ℝ hu) (integrable_const _)
      (Eventually.of_forall fun u y _ => (hd u y).hasFDerivAt)
  refine ⟨fun x => (hder x).differentiableAt, fun x => ?_⟩
  rw [(hder x).fderiv]
  refine (norm_integral_le_of_norm_le_const (μ := μ) (C := (L:ℝ))
    (hl.mono fun _ hu => norm_fderiv_le_of_lipschitz ℝ hu)).trans_eq ?_
  simp [mul_comm]

#print axioms diff_integral
end KineticRiesz.Pro.Tagged.Material
