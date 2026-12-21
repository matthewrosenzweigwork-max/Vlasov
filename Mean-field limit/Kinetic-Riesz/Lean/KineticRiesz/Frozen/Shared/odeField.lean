module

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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.pairField
public import KineticRiesz.Frozen.Shared.rieszForce

/-!
# Frozen definition `KineticRiesz.odeField` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.92-95)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- eq:ode (l.92-95) with coupling `κ` (l.5773; `κ = 1` is eq:ode): normalization `κ/N`,
Riesz force `K_s`. -/
noncomputable def odeField {d N : ℕ} (s : ℝ) (κ : ℝ) : Config d N → Config d N :=
  pairField (κ / N) (rieszForce s)

end KineticRiesz
