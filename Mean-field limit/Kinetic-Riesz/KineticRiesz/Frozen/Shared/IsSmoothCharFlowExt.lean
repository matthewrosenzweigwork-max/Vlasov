module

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
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Characteristic flow from time zero on `[a,b]` of a smooth solution (with external field `G`). -/
@[expose] def IsSmoothCharFlowExt {d : ℕ} (s κ : ℝ) (G : ℝ → Pos d → Pos d)
    (f : ℝ → Phase d → ℝ) (a b : ℝ) (Φ : ℝ → Phase d → Phase d) : Prop :=
  (∀ z, Φ 0 z = z) ∧ ∀ z, ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => Φ u z)
    ((Φ t z).2, κ • rieszFieldSmooth s (f t) (Φ t z).1 + G t (Φ t z).1) (Icc a b) t

end KineticRiesz
