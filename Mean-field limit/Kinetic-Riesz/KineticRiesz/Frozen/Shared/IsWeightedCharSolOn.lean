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
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory Set
open scoped ENNReal NNReal

/-- A pair `(f, Φ)` given on the time interval `[0,T]` (as a subtype) that is the restriction of a
class solution. This is the predicate of the exact `∃!` well-definedness theorem (R-6). -/
@[expose] def IsWeightedCharSolOn {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ≥0)
    (p : (Icc (0 : ℝ) T → Phase d → ℝ) × (Icc (0 : ℝ) T → Phase d → Phase d)) : Prop :=
  ∃ f Φ, IsWeightedCharSol K w f₀ T f Φ ∧ ∀ t : Icc (0 : ℝ) T, f t = p.1 t ∧ Φ t = p.2 t

end KineticRiesz
