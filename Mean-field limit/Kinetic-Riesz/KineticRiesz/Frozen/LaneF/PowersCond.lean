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
# Frozen definition `KineticRiesz.LaneF.PowersCond` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.3809-3818)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- eq:powers (l.3809-3818), exponents for `p = d - q`, `q > 0`. -/
@[expose] def PowersCond (p q : ℕ) (s e β η lam A A' A'' R θ : ℝ) : Prop :=
  0 < β ∧ 0 ≤ η ∧ η < 1 ∧ 0 < lam ∧ lam ≤ β / 2 ∧ A' < A ∧ A'' ≤ A' ∧ 0 < A'' ∧
  0 < R ∧ R < θ ∧ θ < 1 ∧
  β * max (s - (q : ℝ)) 0 < 1 ∧ 2 / ((p : ℝ) - 1) < A ∧ (1 + η) / ((p : ℝ) - 1) < A' ∧
  1 / ((p : ℝ) - 1) < A'' ∧
  A < β ∧ A' < β - lam ∧ A'' < β / 2 ∧ θ < β - A' ∧
  (p = 2 → (1 + A * e) / 2 < R) ∧ (3 ≤ p → (1 + e) / (p : ℝ) < R)

end KineticRiesz.LaneF
