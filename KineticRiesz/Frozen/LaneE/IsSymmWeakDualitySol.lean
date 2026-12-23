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
public import KineticRiesz.Frozen.LaneE.IsSymmFn
public import KineticRiesz.Frozen.LaneE.IsWeakDualitySol
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.IsSymmWeakDualitySol` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex -)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- [BDJ26, after Def. A.1]: for symmetric `F0`, `F` is a symmetric weak duality solution if `F(t)` is
symmetric for all `t` and for every `T` and symmetric final data the dual solution in (ii) can be
chosen symmetric. -/
def IsSymmWeakDualitySol {d N : ℕ} (K : Pos d → Pos d) (F0 : Config d N → ℝ)
    (F : ℝ → Config d N → ℝ) : Prop :=
  IsWeakDualitySol K F0 F ∧ IsSymmFn F0 ∧ (∀ t ∈ Ici (0 : ℝ), IsSymmFn (F t)) ∧
  ∀ T : ℝ, 0 < T → ∀ ΦT : Config d N → ℝ, AEStronglyMeasurable ΦT volume →
    eLpNorm ΦT ∞ volume < ∞ → IsSymmFn ΦT →
    ∃ Φ : ℝ → Config d N → ℝ, IsBackwardWeakSol K T ΦT Φ ∧ (∀ t ∈ Iic T, IsSymmFn (Φ t)) ∧
      ∫ Z, ΦT Z * F T Z = ∫ Z, Φ 0 Z * F0 Z

end KineticRiesz
