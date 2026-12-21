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
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.lawAt
public import KineticRiesz.Frozen.Shared.margLE

/-!
# Frozen definition `KineticRiesz.LaneF.TVGrowing` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.3774-3776)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- eq:tv (l.3774-3776): for every `k = k_N = o(N / log N)`, uniformly on `[0,T]`. -/
@[expose] def TVGrowing {d : ℕ} (Nf : ℕ → ℕ) (F : (n : ℕ) → Config d (Nf n) → Config d (Nf n))
    (T : ℝ) (P : (n : ℕ) → Measure (Config d (Nf n))) (ft : Icc (0 : ℝ) T → Measure (Phase d)) :
    Prop :=
  ∀ k : ℕ → ℕ, (∀ n, 1 ≤ k n) →
    Tendsto (fun n => (k n : ℝ) * Real.log (Nf n) / (Nf n : ℝ)) atTop (𝓝 0) →
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ hk : k n ≤ Nf n, ∀ t : Icc (0 : ℝ) T,
      etvDist (margLE (k n) hk (lawAt (F n) T (P n) t)) (Measure.pi fun _ : Fin (k n) => ft t) ≤ ε

end KineticRiesz.LaneF
