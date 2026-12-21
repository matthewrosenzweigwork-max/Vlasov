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
public import KineticRiesz.Frozen.LaneG.PairParam
public import KineticRiesz.Frozen.LaneG.PairConfig
public import KineticRiesz.Frozen.LaneG.PairR0
public import KineticRiesz.Frozen.LaneG.PairTau
public import KineticRiesz.Frozen.LaneG.PairV0

/-!
# Frozen definition `KineticRiesz.LaneG.IsPairOrbit` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex -)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG
open MeasureTheory Filter Topology Set

/-- `w` is the isolated pair orbit with parameters `k` (`N` total particles): it passes through
closest approach `(r₀A, v₀B)` at time `pairTau`. -/
@[expose] def IsPairOrbit {d : ℕ} (s lam : ℝ) (N : ℕ) (k : PairParam d) (w : ℝ → Config d 2) : Prop :=
  IsGroupOrbit s (lam / N) w ∧
    w (pairTau s lam N k.1 k.2.1 k.2.2.2.2) =
      pairConfig (pairR0 s lam N k.1 k.2.1 • k.2.2.1) (pairV0 s lam N k.1 k.2.1 • k.2.2.2.1)

end KineticRiesz.LaneG
