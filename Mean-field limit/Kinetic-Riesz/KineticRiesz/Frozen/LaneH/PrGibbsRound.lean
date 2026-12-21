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
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.EnergyCond
public import KineticRiesz.Frozen.Shared.InitCond
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.LaneH.EqGibbs
public import KineticRiesz.Frozen.LaneH.IsProbDens
public import KineticRiesz.Frozen.LaneH.IsUniqueSmoothSol
public import KineticRiesz.Frozen.LaneH.LawSeq
public import KineticRiesz.Frozen.LaneH.ObservedEntropy
public import KineticRiesz.Frozen.LaneH.ObservedGibbsEntropy
public import KineticRiesz.Frozen.LaneH.PhaseAtOne
public import KineticRiesz.Frozen.LaneH.RoundV
public import KineticRiesz.Frozen.LaneH.RoundX
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Impl.LaneH.PrGibbsRound
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
public import KineticRiesz.Frozen.LaneG.TimeOne
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity
public import KineticRiesz.Frozen.LaneG.DensLaw

/-!
# Frozen theorem `KineticRiesz.LaneH.pr_gibbs_round` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex -)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false
public section
namespace KineticRiesz.LaneH
open MeasureTheory Filter Topology InformationTheory KineticRiesz
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)

/-- pr:gibbs for the laws of th:round, with the observed-reference clause -/
theorem pr_gibbs_round (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Pos d → ℝ,
      ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∫ x, φ x * spatialDensity (f 1) x = 1 ∧
      ∃ a₀ : ℝ, a₀ < 1 / d ∧ ∀ a : ℝ, a₀ < a → a < 1 / d →
        ∀ b : ℝ, 1 / d < b → b < (1 - a) / (d - 1) →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, ContDiff ℝ ∞ (Q N) ∧ IsProbDens (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
          InitCond f0 (lawSeq Q) ∧ EnergyCond s f0 (lawSeq Q) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → ∀ h : 0 < N,
            ∫ Z, φ (phaseAtOne s Z ⟨0, h⟩).1 ∂(lawSeq Q N) ≤ 1 / 2 + ε) ∧
          (∃ C : ℝ, ∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤
            ENNReal.ofReal (C * N * Real.log N)) ∧
          (∀ Iplus : Finset (Fin d), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            observedEntropy (roundX Iplus ((N : ℝ) ^ (-b))) (lawSeq Q N) f0 ≤ ENNReal.ofReal (ε * N) ∧
            observedEntropy (roundV Iplus ((N : ℝ) ^ (a - b))) (lawSeq Q N) f0 ≤ ENNReal.ofReal (ε * N)) ∧
          (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
          ∀ B : ℝ, ∀ Iplus : Finset (Fin d), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            ∀ β ∈ Set.Icc (0 : ℝ) B,
            observedGibbsEntropy s (roundX Iplus ((N : ℝ) ^ (-b))) (lawSeq Q N) f0 β ≤
              ENNReal.ofReal (ε * N) ∧
            observedGibbsEntropy s (roundV Iplus ((N : ℝ) ^ (a - b))) (lawSeq Q N) f0 β ≤
              ENNReal.ofReal (ε * N) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneH.pr_gibbs_round d hd s hs hsd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz.LaneH
-- FROZEN_ANCHOR_SUFFIX_END
