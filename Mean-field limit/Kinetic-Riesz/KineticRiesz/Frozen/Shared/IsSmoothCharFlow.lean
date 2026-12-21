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
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlowExt
public import KineticRiesz.Frozen.Shared.Phase

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory Set
open scoped ENNReal NNReal

/-- lem:local's characteristic flow (no external field). -/
@[expose] def IsSmoothCharFlow {d : ℕ} (s κ : ℝ) (f : ℝ → Phase d → ℝ) (a b : ℝ)
    (Φ : ℝ → Phase d → Phase d) : Prop :=
  IsSmoothCharFlowExt s κ (fun _ _ => 0) f a b Φ

end KineticRiesz
