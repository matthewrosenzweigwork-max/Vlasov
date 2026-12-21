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

/-!
# Frozen definition `KineticRiesz.LaneG.pairR0` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.5852)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG
open MeasureTheory Filter Topology Set

/-- Closest-approach radius: `r₀ = (2κ/(s p² η))^{1/s}` (l.5852) for `s > 0`;
`r₀ = exp(-p²/(2κ))` (eq:logorbit, l.5893) for `s = 0`. Here `e` is `η` resp. `b`. -/
@[expose] def pairR0 (s lam : ℝ) (N : ℕ) (p e : ℝ) : ℝ :=
  if s = 0 then Real.exp (-(p ^ 2) / (2 * pairKappa s lam N))
  else (2 * pairKappa s lam N / (s * p ^ 2 * e)) ^ (1 / s)

end KineticRiesz.LaneG
