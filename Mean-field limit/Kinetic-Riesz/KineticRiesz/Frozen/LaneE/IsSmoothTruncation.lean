module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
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
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.Fluct.IsSmoothTruncation` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.3464-3467)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- Smooth approximants `K^{(λ)}`, `λ = 2^{-n}`, of the truncation `K(1 - χ(·/λ))` (telescoped
`K_far + ∑_{r>λ} K_r`, T-A4), uniformly within `λ`, with bounded derivatives of all orders
(l.3464-3467). Broad class (R-E7); `n : ℕ` (R-E9). -/
def Fluct.IsSmoothTruncation {d : ℕ} (K : Pos d → Pos d) (χ : Pos d → ℝ) (Kl : ℕ → Pos d → Pos d) :
    Prop :=
  ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Kl n) ∧
    (∀ j : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j (Kl n) y‖ ≤ C) ∧
    ∀ y, ‖Kl n y - (1 - χ ((2 : ℝ) ^ n • y)) • K y‖ ≤ (1 / 2 : ℝ) ^ n

end KineticRiesz
