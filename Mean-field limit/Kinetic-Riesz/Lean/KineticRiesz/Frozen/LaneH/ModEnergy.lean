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
public import KineticRiesz.Frozen.LaneH.PotI
public import KineticRiesz.Frozen.LaneH.PotP
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.rieszPotential
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
public import KineticRiesz.Frozen.LaneG.TimeOne
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity
public import KineticRiesz.Frozen.LaneG.DensLaw

/-!
# Frozen definition `KineticRiesz.LaneH.modEnergy` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.3161)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
namespace KineticRiesz.LaneH
open MeasureTheory Filter Topology InformationTheory KineticRiesz
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)

/-- modulated energy `𝒟_N` (eq:modG, l.3161) -/
@[expose] noncomputable def modEnergy {d N : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Z : Config d N) : ℝ :=
  (1 / (N : ℝ)) * (∑ i, ∑ j, if i < j then rieszPotential s ((Z i).1 - (Z j).1) else 0)
    - ∑ i, potP s f₀ (Z i).1 + (N : ℝ) * potI s f₀ / 2

end KineticRiesz.LaneH
