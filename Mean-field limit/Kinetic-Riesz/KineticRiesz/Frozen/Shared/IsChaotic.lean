module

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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.marg
public import KineticRiesz.Frozen.Shared.prodLaw

/-!
# Frozen definition `KineticRiesz.IsChaotic` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.119-123)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- `f₀`-chaotic sequence of symmetric laws (l.119-123), weak convergence by its defining
integral condition. -/
def IsChaotic {d : ℕ} (Q : (N : ℕ) → Measure (Config d N)) (f₀ : Phase d → ℝ) : Prop :=
  (∀ N, IsProbabilityMeasure (Q N)) ∧ (∀ N, IsSymmetric (Q N)) ∧
    ∀ k, 1 ≤ k → ∀ φ : BoundedContinuousFunction (Config d k) ℝ,
      Tendsto (fun n => ∫ Z, φ Z ∂(marg k n (Q (k + n)))) atTop (𝓝 (∫ Z, φ Z ∂(prodLaw f₀ k)))

end KineticRiesz
