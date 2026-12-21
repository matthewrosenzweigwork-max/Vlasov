module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.LaneH.ModEnergyWellDefined
public import KineticRiesz.Frozen.LaneH.GibbsRef
public import KineticRiesz.Frozen.LaneH.PartitionFn
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
public import KineticRiesz.Frozen.LaneG.TimeOne
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity
public import KineticRiesz.Frozen.LaneG.DensLaw

/-!
# Frozen definition `KineticRiesz.LaneH.EqGibbs` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.8315)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
namespace KineticRiesz.LaneH
open MeasureTheory Filter Topology InformationTheory KineticRiesz
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)

/-- eq:gibbs (l.8315) for a law sequence; `0 < Z_{N,β} < ∞` and both entropies finite are asserted, so
no junk value of the division or of `toReal` can satisfy it (R-4). -/
@[expose] def EqGibbs {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N))
    (B : ℝ) : Prop :=
  ModEnergyWellDefined s f₀ ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
    partitionFn s N f₀ β ≠ 0 ∧ partitionFn s N f₀ β ≠ ⊤ ∧
    klDiv (Q N) (gibbsRef s N f₀ β) ≠ ⊤ ∧ klDiv (Q N) (prodLaw f₀ N) ≠ ⊤ ∧
    (1 / (N : ℝ)) * |(klDiv (Q N) (gibbsRef s N f₀ β)).toReal -
      (klDiv (Q N) (prodLaw f₀ N)).toReal| ≤ ε

end KineticRiesz.LaneH
