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

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Velocity slab `D_ν = ℝ^d × (ν + [-1,1]^d)` (L344). -/
@[expose] def velocitySlab {d : ℕ} (ν : Fin d → ℤ) : Set (Phase d) :=
  {z | ∀ i, |z.2.ofLp i - (ν i : ℝ)| ≤ 1}

end KineticRiesz
