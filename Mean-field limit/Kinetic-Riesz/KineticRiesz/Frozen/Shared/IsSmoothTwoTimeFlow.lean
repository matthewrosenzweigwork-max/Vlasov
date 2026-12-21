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
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Two-time characteristic flow `Z_{u,t}` on `[a,b]` of a smooth solution (requested by C, G). -/
@[expose] def IsSmoothTwoTimeFlow {d : ℕ} (s κ : ℝ) (f : ℝ → Phase d → ℝ) (a b : ℝ)
    (Z : ℝ → ℝ → Phase d → Phase d) : Prop :=
  ∀ t ∈ Icc a b, ∀ z, Z t t z = z ∧ ∀ u ∈ Icc a b, HasDerivWithinAt (fun r => Z r t z)
    ((Z u t z).2, κ • rieszFieldSmooth s (f u) (Z u t z).1) (Icc a b) u

end KineticRiesz
