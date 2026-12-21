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
public import KineticRiesz.Frozen.LaneF.DataSp
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.densMeas

/-!
# Frozen definition `KineticRiesz.LaneF.LikeCond` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.3767-3771)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- eq:like (l.3767-3771) for the representative laws `R_n = (Ξ j).map Prod.fst`. -/
@[expose] def LikeCond {d q : ℕ} (μ : Phase d → ℝ) (δ : ℝ) (nG : ℕ → ℕ)
    (side : (j : ℕ) → Fin (nG j) → Fin q → ℕ) (Ξ : (j : ℕ) → Measure (DataSp d q (nG j) (side j))) :
    Prop :=
  ∃ R' : (j : ℕ) → Measure (Fin (nG j) → Phase d),
    (∀ j, R' j ≤ (Ξ j).map Prod.fst) ∧
    (∀ j, R' j ≤ ((nG j : ℝ≥0∞) ^ δ) • Measure.pi (fun _ : Fin (nG j) => densMeas μ)) ∧
    Tendsto (fun j => R' j univ) atTop (𝓝 1)

end KineticRiesz.LaneF
