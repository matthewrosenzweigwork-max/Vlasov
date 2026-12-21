-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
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
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.SurvivesOn
public import KineticRiesz.Frozen.Shared.lawAt
public import KineticRiesz.Frozen.Shared.margLE
public import KineticRiesz.Frozen.Shared.pairField
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.vlasovTStar
public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.Shared.ForceL1W1Inf
public import KineticRiesz.Frozen.Shared.IsDistribSolution
public import KineticRiesz.Frozen.Shared.IsForceOf
public import KineticRiesz.Frozen.Shared.SpatialL2Lp
public import KineticRiesz.Impl.LaneA.CorWeak

/-!
# Frozen theorem `KineticRiesz.cor_weak` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.305-319)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/


set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz

theorem cor_weak {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (K : Pos d → Pos d) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d)
    (hg : IsDistribSolution f₀ T g G) (hG : IsForceOf K T g G)
    (hρ : (3 ≤ d ∧ ∃ p : ℝ, (1 < p ∧ p ≤ 2 ∧ 2 * (d : ℝ) / (2 * d - s - 2) < p ∧
        ((d : ℝ) - 1) / (d - 1 - s) ≤ p) ∧ SpatialL2Lp T g p) ∨
      (d = 2 ∧ ForceL1W1Inf T G)) :
    ∃ _hT : (T : ℝ≥0∞) < vlasovTStar K w f₀,
      ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
        (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d),
          IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (g t : Measure (Phase d)) = volume.withDensity (fun z => ENNReal.ofReal (f t z)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneA.cor_weak hd s hs0 hs K hKreg CK hK w f₀ hw hlen T g G hg hG hρ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz
-- FROZEN_ANCHOR_SUFFIX_END
