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
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Frozen.Shared.marg
public import KineticRiesz.Frozen.Shared.rieszPotential
public import KineticRiesz.Frozen.Shared.spatialDensityL
public import KineticRiesz.Frozen.LaneC.Contig.IsChaoticM
public import KineticRiesz.Frozen.LaneC.Contig.MeanPot
public import KineticRiesz.Frozen.LaneC.Contig.SelfEnergy
public import KineticRiesz.Frozen.LaneC.Contig.ModEnergy
public import KineticRiesz.Frozen.LaneC.Contig.PartitionFn
public import KineticRiesz.Frozen.LaneC.Contig.ModGibbs
public import KineticRiesz.Impl.LaneC.ContigCandidate

/-!
# Provider for `KineticRiesz.cor_contig` (quarantined until sealed)

The literal accepted header over the frozen `KineticRiesz.LaneC.Contig` definitions, closed by one
application of the accepted, kernel-checked `Contig.cor_contig_candidate` (KERNEL_CONTIG_V2E_v1,
export c721a511). The Impl copies in `Impl.LaneC.ContigDefs` have byte-identical bodies; the `rfl`
pins below record that definitional identity. Imported only by the frozen anchor.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Impl.LaneC
variable {d : ℕ}

theorem frozen_IsChaoticM_eq :
    @KineticRiesz.LaneC.Contig.IsChaoticM = @KineticRiesz.Impl.LaneC.Contig.IsChaoticM := rfl
theorem frozen_meanPot_eq :
    @KineticRiesz.LaneC.Contig.meanPot = @KineticRiesz.Impl.LaneC.Contig.meanPot := rfl
theorem frozen_selfEnergy_eq :
    @KineticRiesz.LaneC.Contig.selfEnergy = @KineticRiesz.Impl.LaneC.Contig.selfEnergy := rfl
theorem frozen_modEnergy_eq :
    @KineticRiesz.LaneC.Contig.modEnergy = @KineticRiesz.Impl.LaneC.Contig.modEnergy := rfl
theorem frozen_partitionFn_eq :
    @KineticRiesz.LaneC.Contig.partitionFn = @KineticRiesz.Impl.LaneC.Contig.partitionFn := rfl
theorem frozen_modGibbs_eq :
    @KineticRiesz.LaneC.Contig.modGibbs = @KineticRiesz.Impl.LaneC.Contig.modGibbs := rfl

open KineticRiesz.LaneC.Contig (IsChaoticM modGibbs)

theorem cor_contig (s : ℝ) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) / 2)
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hρ : ∃ Mρ : ℝ≥0∞, Mρ < ∞ ∧ ∀ᵐ x : Pos d, spatialDensityL f₀ x ≤ Mρ)
    (hlog : s = 0 → ∃ R : ℝ, ∀ᵐ x : Pos d, R < ‖x‖ → spatialDensityL f₀ x = 0)
    (β : ℕ → ℝ) (B : ℝ) (hβ : ∀ N, 0 ≤ β N ∧ β N ≤ B) :
    (ContiguousTo (fun N => modGibbs s f₀ N (β N)) (prodLaw f₀) ∧
      ContiguousTo (prodLaw f₀) (fun N => modGibbs s f₀ N (β N))) ∧
    ∀ t : ℝ, ∀ ht : 0 ≤ t,
      (∀ N : ℕ,
        AEMeasurable (fun Z => particlePath (odeField s 1) t Z ⟨t, ht, le_rfl⟩) (prodLaw f₀ N) ∧
        AEMeasurable (fun Z => particlePath (odeField s 1) t Z ⟨t, ht, le_rfl⟩)
          (modGibbs s f₀ N (β N))) ∧
      ∀ μ : Measure (Phase d), IsProbabilityMeasure μ →
      (IsChaoticM (fun N => lawAt (odeField s 1) t (prodLaw f₀ N) ⟨t, ht, le_rfl⟩) μ ↔
       IsChaoticM (fun N => lawAt (odeField s 1) t (modGibbs s f₀ N (β N)) ⟨t, ht, le_rfl⟩) μ) :=
  KineticRiesz.Impl.LaneC.Contig.cor_contig_candidate s hs0 hs f₀ hf₀ hρ hlog β B hβ

end KineticRiesz.Impl.LaneC
