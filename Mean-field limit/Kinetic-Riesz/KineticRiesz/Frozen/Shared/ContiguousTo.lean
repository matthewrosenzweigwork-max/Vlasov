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
# Frozen definition `KineticRiesz.ContiguousTo` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.166-169)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- Contiguity (l.166-169); plain measures, so subprobabilities are allowed (l.170). -/
def ContiguousTo {d : ℕ} (G P : (N : ℕ) → Measure (Config d N)) : Prop :=
  ∀ A : (N : ℕ) → Set (Config d N), (∀ N, MeasurableSet (A N)) →
    Tendsto (fun N => P N (A N)) atTop (𝓝 0) → Tendsto (fun N => G N (A N)) atTop (𝓝 0)

end KineticRiesz
