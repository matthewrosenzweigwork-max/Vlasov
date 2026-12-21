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
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.LaneG.IsGroupOrbit

/-!
# Frozen definition `KineticRiesz.LaneG.IsTripleOrbit` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.6062-6063)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG
open MeasureTheory Filter Topology Set

/-- `w` is the isolated triple orbit whose central phase is `X` in internal units
(length and time in units `(λ/N)^{1/s}`, l.6062-6063; velocities unscaled). -/
@[expose] def IsTripleOrbit {d : ℕ} (s lam : ℝ) (N : ℕ) (X : Config d 3) (w : ℝ → Config d 3) : Prop :=
  IsGroupOrbit s (lam / N) w ∧ w 0 = fun a => ((lam / N) ^ (1 / s) • (X a).1, (X a).2)

end KineticRiesz.LaneG
