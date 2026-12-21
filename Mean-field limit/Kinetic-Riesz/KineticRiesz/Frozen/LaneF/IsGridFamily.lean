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

/-!
# Frozen definition `KineticRiesz.LaneF.IsGridFamily` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.3819-3824)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- Grid clause of lem:powers (l.3819-3824): eventually in `N`, `n N` rectangular product grids with
positive integer side lengths and total cardinality `N`; `m N ∼ (n N)^β`; all but `O(n^η)` grids are
cubes of side `m`; among the exceptions `O(1)` special grids have sides `m + O(√m)`, the others
`m + O(n^λ)`. The grid with side vector `side N i` is `∏_ℓ {2πk/side : 0 ≤ k < side}` (`gridAngle`). -/
@[expose] def IsGridFamily (q : ℕ) (β η lam : ℝ) (n m : ℕ → ℕ)
    (side : (N : ℕ) → Fin (n N) → Fin q → ℕ) : Prop :=
  Asymptotics.IsEquivalent atTop (fun N => (m N : ℝ)) (fun N => (n N : ℝ) ^ β) ∧
  ∃ C : ℝ, ∀ᶠ N in atTop,
    (∀ i ℓ, 0 < side N i ℓ) ∧ (∑ i, ∏ ℓ, side N i ℓ) = N ∧
    ∃ spec exc : Finset (Fin (n N)), spec ⊆ exc ∧
      (exc.card : ℝ) ≤ C * (n N : ℝ) ^ η ∧ (spec.card : ℝ) ≤ C ∧
      (∀ i, i ∉ exc → ∀ ℓ, side N i ℓ = m N) ∧
      (∀ i ∈ spec, ∀ ℓ, |(side N i ℓ : ℝ) - (m N : ℝ)| ≤ C * Real.sqrt (m N : ℝ)) ∧
      (∀ i ∈ exc \ spec, ∀ ℓ, |(side N i ℓ : ℝ) - (m N : ℝ)| ≤ C * (n N : ℝ) ^ lam)

end KineticRiesz.LaneF
