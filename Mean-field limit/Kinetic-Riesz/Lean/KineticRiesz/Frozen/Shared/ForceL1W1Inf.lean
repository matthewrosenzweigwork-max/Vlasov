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
public import KineticRiesz.Frozen.Shared.Pos

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Force in `L¹(0,T; W^{1,∞})`, Lipschitz representative (cor:weak, `d = 2`). -/
@[expose] def ForceL1W1Inf {d : ℕ} (T : ℝ) (G : ℝ → Pos d → Pos d) : Prop :=
  ∃ a : ℝ → ℝ, IntegrableOn a (Ioo 0 T) ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    (∀ x, ‖G t x‖ ≤ a t) ∧ LipschitzWith (Real.toNNReal (a t)) (G t)

end KineticRiesz
