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

/-!
# Frozen definition `KineticRiesz.logDerivAlong` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.840)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- `D_N log Q` along the field `F`, including the time derivative, set to zero on `{Q = 0}`
(l.840, l.964). -/
noncomputable def logDerivAlong {d N : ℕ} (F : Config d N → Config d N)
    (Q : ℝ → Config d N → ℝ) (t : ℝ) (Z : Config d N) : ℝ :=
  open Classical in
  if Q t Z = 0 then 0 else (fderiv ℝ (fun p : ℝ × Config d N => Q p.1 p.2) (t, Z) (1, F Z)) / Q t Z

end KineticRiesz
