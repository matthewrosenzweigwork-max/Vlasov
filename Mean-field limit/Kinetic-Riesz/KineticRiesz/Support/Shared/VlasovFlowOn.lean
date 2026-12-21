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
public import KineticRiesz.Frozen.Shared.IsWeightedCharSolOn
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The characteristic flow `Φ_t` from time zero, `t ∈ [0,T]`, from the same `∃!` proof. -/
@[expose] noncomputable def vlasovFlowOn {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {T : ℝ≥0} (h : ∃! p, IsWeightedCharSolOn K w f₀ T p) : Icc (0 : ℝ) T → Phase d → Phase d :=
  (Classical.choose h).2

end KineticRiesz
