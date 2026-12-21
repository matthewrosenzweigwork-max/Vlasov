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
public import KineticRiesz.Frozen.LaneF.NoiseOK
public import KineticRiesz.Frozen.LaneF.ArrayMap

/-!
# Frozen definition `KineticRiesz.LaneF.AdmData` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.3765)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- Admissible random data of Sec. 4.1/th:class: probability; pairwise distinct positions a.s.
(l.3765); eq:noise with probability → 1 (l.3747-3751); `y = w = 0` when `q = 0` (l.3746). -/
@[expose] def AdmData {d q : ℕ} (hq : 2 * q ≤ d) (θ : ℝ) (nG : ℕ → ℕ)
    (side : (j : ℕ) → Fin (nG j) → Fin q → ℕ) (Ξ : (j : ℕ) → Measure (DataSp d q (nG j) (side j))) :
    Prop :=
  (∀ j, IsProbabilityMeasure (Ξ j)) ∧
  (∀ j, ∀ᵐ ξ ∂(Ξ j), Function.Injective (fun a => (arrayMap hq ξ a).1)) ∧
  Tendsto (fun j => Ξ j {ξ | ¬ NoiseOK θ ξ.2.1 ξ.2.2}) atTop (𝓝 0) ∧
  (q = 0 → ∀ j, ∀ᵐ ξ ∂(Ξ j), ξ.2.1 = 0 ∧ ξ.2.2 = 0)

end KineticRiesz.LaneF
