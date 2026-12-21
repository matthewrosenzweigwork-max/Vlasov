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
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.LaneE.IsBackwardWeakSol
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.IsWeakDualitySol` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex -)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- [BDJ26, Def. A.1(ii)], `α = 0`: `F ∈ L^∞_loc(ℝ_+; L¹(D^N))` is a global weak duality solution of the
Liouville equation with initial data `F0 ∈ L¹(D^N)`: `F ∈ C(ℝ_+; wL¹_loc(D^N))` and for every `T > 0`
and `ΦT ∈ L^∞(D^N)` there is a global bounded weak backward solution with final data `ΦT` such that
`∫ ΦT F(T) = ∫ Φ(0) F0` (A.2). -/
def IsWeakDualitySol {d N : ℕ} (K : Pos d → Pos d) (F0 : Config d N → ℝ)
    (F : ℝ → Config d N → ℝ) : Prop :=
  Integrable F0 ∧
  (∀ t ∈ Ici (0 : ℝ), Integrable (F t)) ∧
  (∀ T : ℝ, ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t ∈ Icc 0 T, eLpNorm (F t) 1 volume ≤ C) ∧
  (∀ φ : Config d N → ℝ, Measurable φ → (∃ C : ℝ, ∀ Z, |φ Z| ≤ C) → HasCompactSupport φ →
    ContinuousOn (fun t => ∫ Z, φ Z * F t Z) (Ici 0)) ∧
  ∀ T : ℝ, 0 < T → ∀ ΦT : Config d N → ℝ, AEStronglyMeasurable ΦT volume →
    eLpNorm ΦT ∞ volume < ∞ →
    ∃ Φ : ℝ → Config d N → ℝ, IsBackwardWeakSol K T ΦT Φ ∧
      ∫ Z, ΦT Z * F T Z = ∫ Z, Φ 0 Z * F0 Z

end KineticRiesz
