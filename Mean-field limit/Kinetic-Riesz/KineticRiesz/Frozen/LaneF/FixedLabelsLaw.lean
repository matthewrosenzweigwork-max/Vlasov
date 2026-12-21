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
public import KineticRiesz.Frozen.LaneF.PathOf
public import KineticRiesz.Frozen.Shared.Phase

/-!
# Frozen definition `KineticRiesz.LaneF.FixedLabelsLaw` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.395-396)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- "the trajectories of any fixed number of labels converge in law to independent Vlasov
characteristics" (l.395-396). -/
@[expose] def FixedLabelsLaw {d : ℕ} (Nf : ℕ → ℕ) (F : (n : ℕ) → Config d (Nf n) → Config d (Nf n))
    (T : ℝ) (P : (n : ℕ) → Measure (Config d (Nf n))) (μ₀ : Measure (Phase d))
    (γ : Phase d → C(Icc (0 : ℝ) T, Phase d)) : Prop :=
  ∀ k, 1 ≤ k → ∀ φ : BoundedContinuousFunction (Fin k → C(Icc (0 : ℝ) T, Phase d)) ℝ,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ hk : k ≤ Nf n,
      |∫ Z, φ (fun i => pathOf (F n) T Z (Fin.castLE hk i)) ∂(P n)
        - ∫ z, φ (fun i => γ (z i)) ∂(Measure.pi fun _ : Fin k => μ₀)| ≤ ε

end KineticRiesz.LaneF
