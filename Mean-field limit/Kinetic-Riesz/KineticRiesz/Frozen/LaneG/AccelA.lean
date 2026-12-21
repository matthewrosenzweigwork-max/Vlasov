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
public import KineticRiesz.Frozen.LaneG.SepB

/-!
# Frozen definition `KineticRiesz.LaneG.accelA` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.6211-6213)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG
open MeasureTheory Filter Topology Set

/-- `A_N` (l.6211-6213, constant normalized to one; `A_N = N^{20}` for `s = 0`, l.6225). -/
@[expose] def accelA (d : ℕ) (s D : ℝ) (N : ℕ) : ℝ :=
  if s = 0 then (N : ℝ) ^ (20 : ℝ)
  else (1 + Real.log N) ^ 2 * (1 + sepB D N ^ ((d : ℝ) - s - 1) + (N : ℝ)⁻¹ * sepB D N ^ (-s - 1))

end KineticRiesz.LaneG
