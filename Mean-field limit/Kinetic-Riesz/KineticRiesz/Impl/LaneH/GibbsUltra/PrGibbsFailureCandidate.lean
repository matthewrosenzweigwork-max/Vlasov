module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FailureFamilyProvider
public import KineticRiesz.Impl.LaneH.GibbsUltra.FailureGibbsFinish
public import KineticRiesz.Impl.LaneH.GibbsUltra.SmallRangePartition
public import KineticRiesz.Impl.LaneH.GibbsUltra.SignedMeanModulation

public import Mathlib.Probability.Moments.Covariance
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
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity
public import KineticRiesz.Frozen.LaneG.DensLaw
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
public import KineticRiesz.Frozen.LaneG.TimeOne
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.SurvivesUniquelyOn
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Impl.LaneC.FailIII.I3Dk
public import KineticRiesz.Impl.LaneD.FivDensA3

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open KineticRiesz.LaneG KineticRiesz.LaneH MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-- Manuscript pr:gibbs failure-family clause (l.8313–8317), pending statement intake.
All fields of the original constructed failure theorem are retained before adding
the uniform Gibbs conclusion for the very same selected density sequence. -/
theorem pr_gibbs_failure (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    let m : ℕ := if 2 ≤ d then 2 else 3
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Q : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
      InitCond f₀ (fun N => densLaw (Q N)) ∧ EnergyCond s f₀ (fun N => densLaw (Q N)) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Q N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Q N))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        ∫ x, φ x * spatialDensity (f 1) x = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Q (m * (n + 1) - 1 + 1))) ≤ 1 / 2 + ε) ∧
      (∀ hd : 2 ≤ d, ∀ A : Pos d ≃ₗᵢ[ℝ] Pos d,
        A (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
            EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1 →
          ∀ x v, f₀ (A x, A v) = f₀ (x, v)) ∧
      (0 < s → Tendsto (fun n : ℕ =>
          InformationTheory.klDiv (densLaw (Q (m * n))) (prodLaw f₀ (m * n)) /
            ENNReal.ofReal (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)))
          atTop (𝓝 (ENNReal.ofReal (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1))))) ∧
      (s = 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * ((2 * n : ℕ) : ℝ) ^ 2) ≤
            InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ∧
          InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ≤
            ENNReal.ofReal (C * ((2 * n : ℕ) : ℝ) ^ 2)) ∧
      (∀ B : ℝ, EqGibbs s f₀ (fun N => densLaw (Q N)) B) := by
  exact failureGibbsFinish d s hs
    (KineticRiesz.Impl.LaneG.FailureSplit.th_failure_with_product_padding
      KineticRiesz.Impl.LaneC.FailIII.i3dk_v2 KineticRiesz.Impl.LaneD.Fiv5.densA d s hs)

end KineticRiesz.Impl.LaneH.GibbsUltra
