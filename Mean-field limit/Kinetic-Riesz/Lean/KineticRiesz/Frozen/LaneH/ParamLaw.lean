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
public import KineticRiesz.Frozen.LaneH.CenterEvent
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
public import KineticRiesz.Frozen.LaneG.TimeOne
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity
public import KineticRiesz.Frozen.LaneG.DensLaw

/-!
# Frozen definition `KineticRiesz.LaneH.paramLaw` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex -)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
namespace KineticRiesz.LaneH
open MeasureTheory Filter Topology InformationTheory KineticRiesz
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)

/-- `π`: `L` independent restricted (center, boost) pairs conditioned on the event. W-H1: every statement
asserts `IsProbabilityMeasure π` as a conclusion. -/
@[expose] noncomputable def paramLaw {d : ℕ} (L : ℕ) (cη pη : Pos d → ℝ) (B C₀ R₀ : ℝ) :
    Measure (Fin L → Pos d × Pos d) :=
  ProbabilityTheory.cond (Measure.pi (fun _ : Fin L => (densLaw cη).prod (densLaw pη)))
    {ϖ | CenterEvent B C₀ R₀ ϖ}

end KineticRiesz.LaneH
