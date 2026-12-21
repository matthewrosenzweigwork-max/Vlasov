module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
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
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.LaneF.AngMom
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.phaseRotation

/-!
# Frozen definition `KineticRiesz.LaneF.BumpWith` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.3737-3741)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- eq:bump (l.3737-3741) with its fixed function `h` and constant `c`. `BumpForm` is `∃ c h` of this body. -/
@[expose] def BumpWith {d : ℕ} (q : ℕ) (hq : 2 * q ≤ d) (c : ℝ) (h μ : Phase d → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧
    (∀ α z, h (phaseRotation q hq α z) = h z) ∧
    (∀ z, μ z = if 0 < h z then c * Real.exp (-1 / h z) else 0) ∧
    {z | 0 < h z}.Nonempty ∧ IsCompact (closure {z | 0 < h z}) ∧
    closure {z | 0 < h z} ⊆ {z | ∀ j, angMom q hq j z ≠ 0} ∧
    ∫⁻ z, ENNReal.ofReal (μ z) = 1

end KineticRiesz.LaneF
