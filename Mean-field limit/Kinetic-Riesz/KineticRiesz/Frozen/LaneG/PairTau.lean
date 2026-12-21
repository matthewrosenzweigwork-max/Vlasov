module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import KineticRiesz.Frozen.LaneG.PairKappa
public import KineticRiesz.Frozen.LaneG.PairR0

/-!
# Frozen definition `KineticRiesz.LaneG.pairTau` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.5853)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG
open MeasureTheory Filter Topology Set

/-- Time of closest approach measured from the central time: the central phase is the phase at time
`r₀u₀/p` after closest approach (l.5853), resp. at scaled time `u₀` (eq:logorbit). -/
@[expose] def pairTau (s lam : ℝ) (N : ℕ) (p e u₀ : ℝ) : ℝ :=
  if s = 0 then -(u₀ * pairR0 s lam N p e / Real.sqrt (pairKappa s lam N))
  else -(pairR0 s lam N p e * u₀ / p)

end KineticRiesz.LaneG
