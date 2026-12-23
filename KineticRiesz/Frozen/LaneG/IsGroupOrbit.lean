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
public import KineticRiesz.Frozen.Shared.NoCollision
public import KineticRiesz.Frozen.Shared.pairField
public import KineticRiesz.Frozen.Shared.rieszForce

/-!
# Frozen definition `KineticRiesz.LaneG.IsGroupOrbit` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.5835-5839)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG
open MeasureTheory Filter Topology Set

/-- An isolated group motion: global collision-free solution of the group's own equations with
coupling `c` (`c = λ/N`, "the equation without the other groups", l.5835-5839, l.6062-6066). -/
@[expose] def IsGroupOrbit {d m : ℕ} (s c : ℝ) (w : ℝ → Config d m) : Prop :=
  (∀ t, NoCollision (w t)) ∧ ∀ t, HasDerivAt w (pairField c (rieszForce s) (w t)) t

end KineticRiesz.LaneG
