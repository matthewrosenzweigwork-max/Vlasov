module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.SurvivesOn
public import KineticRiesz.Frozen.Shared.lawAt
public import KineticRiesz.Frozen.Shared.margLE
public import KineticRiesz.Frozen.Shared.pairField
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.vlasovTStar
public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.Shared.ForceL1W1Inf
public import KineticRiesz.Frozen.Shared.IsDistribSolution
public import KineticRiesz.Frozen.Shared.IsForceOf
public import KineticRiesz.Frozen.Shared.SpatialL2Lp
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Frozen.Shared.marg
public import KineticRiesz.Frozen.Shared.rieszPotential
public import KineticRiesz.Frozen.Shared.spatialDensityL


set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Impl.LaneC.Contig
variable {d : ℕ}

/-- μ-chaos for an arbitrary probability measure (cor:contig, l.3167-3168). -/
@[expose] def IsChaoticM (Q : (N : ℕ) → Measure (Config d N)) (μ : Measure (Phase d)) : Prop :=
  ∀ k, 1 ≤ k → ∀ φ : BoundedContinuousFunction (Config d k) ℝ,
    Tendsto (fun n => ∫ Z, φ Z ∂(marg k n (Q (k + n)))) atTop
      (𝓝 (∫ Z, φ Z ∂(Measure.pi fun _ : Fin k => μ)))

@[expose] noncomputable def meanPot (s : ℝ) (f₀ : Phase d → ℝ) (x : Pos d) : ℝ :=
  ∫ y, rieszPotential s (x - y) * (spatialDensityL f₀ y).toReal
@[expose] noncomputable def selfEnergy (s : ℝ) (f₀ : Phase d → ℝ) : ℝ :=
  ∫ x, meanPot s f₀ x * (spatialDensityL f₀ x).toReal
@[expose] noncomputable def modEnergy {N : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Z : Config d N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (if i < j then rieszPotential s ((Z i).1 - (Z j).1) else 0)
    - ∑ i : Fin N, meanPot s f₀ (Z i).1 + N * selfEnergy s f₀ / 2
@[expose] noncomputable def partitionFn (s : ℝ) (f₀ : Phase d → ℝ) (N : ℕ) (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ Z, ENNReal.ofReal (Real.exp (-β * modEnergy s f₀ Z)) ∂(prodLaw f₀ N)
@[expose] noncomputable def modGibbs (s : ℝ) (f₀ : Phase d → ℝ) (N : ℕ) (β : ℝ) :
    Measure (Config d N) :=
  (prodLaw f₀ N).withDensity fun Z =>
    ENNReal.ofReal (Real.exp (-β * modEnergy s f₀ Z)) / partitionFn s f₀ N β

end KineticRiesz.Impl.LaneC.Contig
