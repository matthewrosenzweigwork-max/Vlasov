-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.LaneH.ObservedEntropy
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.marg
public import KineticRiesz.Frozen.Shared.prodDensity
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Impl.LaneH.ThRoundOddNPatch
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
public import KineticRiesz.Frozen.LaneG.TimeOne
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity
public import KineticRiesz.Frozen.LaneG.DensLaw

/-!
# Frozen theorem `KineticRiesz.LaneH.th_round_oddN_patch` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.6811)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false
public section
namespace KineticRiesz.LaneH
open MeasureTheory Filter Topology InformationTheory KineticRiesz
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)

/-- SF-10 odd-N patch (internal helper node `th:round#oddN-patch`, not a numbered statement): the product
law satisfies, at every size, the all-N clauses of th:round other than eq:energy (eq:energy for i.i.d. data
is the shared node R-IID, owner B). Source precedent: th:failure's proof, l.6811. -/
theorem th_round_oddN_patch (d : ℕ) (f0 : Phase d → ℝ) (hf : IsProbDensity f0) :
    (∀ n : ℕ, marg 1 n (prodLaw f0 (1 + n)) = prodLaw f0 1) ∧
    (∀ k n : ℕ, klDiv (marg k n (prodLaw f0 (k + n))) (prodLaw f0 k) = 0) ∧
    (∀ N : ℕ, klDiv (prodLaw f0 N) (prodLaw f0 N) = 0) ∧
    (∀ D : Phase d → Phase d, Measurable D → ∀ N : ℕ, observedEntropy D (prodLaw f0 N) f0 = 0) ∧
    (∀ N : ℕ, IsSymmetric (prodLaw f0 N)) ∧
    (∀ N : ℕ, prodLaw f0 N = densLaw (prodDensity (N := N) f0)) ∧
    (ContDiff ℝ ∞ f0 → ∀ N : ℕ, ContDiff ℝ ∞ (prodDensity (N := N) f0)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneH.th_round_oddN_patch d f0 hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz.LaneH
-- FROZEN_ANCHOR_SUFFIX_END
