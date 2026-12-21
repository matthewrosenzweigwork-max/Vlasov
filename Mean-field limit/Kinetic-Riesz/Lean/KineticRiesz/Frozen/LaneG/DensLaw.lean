module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Frozen definition `KineticRiesz.LaneG.densLaw` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.119)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-- Law with density `q` with respect to Lebesgue measure (l.119 identification), on configuration
space `Config d N = (Phase d)^N`. The shared `KineticRiesz.densMeas` has the same body but is typed on
`Phase d` only, so it cannot carry `Q_N : Config d N → ℝ`; on `Phase d` the two agree
(`densLaw_eq_densMeas`, by `rfl`). -/
@[expose] def densLaw {α : Type*} [MeasureSpace α] (q : α → ℝ) : Measure α :=
  volume.withDensity fun z => ENNReal.ofReal (q z)

end KineticRiesz.LaneG
