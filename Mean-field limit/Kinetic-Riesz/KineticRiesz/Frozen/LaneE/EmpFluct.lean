module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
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
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.LaneE.PhaseE
public import KineticRiesz.Frozen.LaneE.ToE
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.SurvivesUniquelyOn
public import KineticRiesz.Frozen.Shared.newtonField
public import KineticRiesz.Frozen.Shared.particlePath

/-!
# Frozen definition `KineticRiesz.Fluct.empFluct` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.3208-3209)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- `ζ_N(t)` tested against `φ`, along the `1/(N-1)` particle path; whole path zero on breakdown
(l.3208-3209). -/
def Fluct.empFluct {d : ℕ} (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ) (T : ℝ≥0) (N : ℕ)
    (Z : Config d N) (t : Icc (0 : ℝ) T) (φ : 𝓢(PhaseE d, ℂ)) : ℂ :=
  open Classical in
  if SurvivesUniquelyOn (newtonField K) T Z then
    ((Real.sqrt N)⁻¹ : ℂ) * ∑ i, (φ (toE d (particlePath (newtonField K) T Z t i)) -
      ∫ y, φ (toE d y) * (f t y : ℂ))
  else 0

end KineticRiesz
