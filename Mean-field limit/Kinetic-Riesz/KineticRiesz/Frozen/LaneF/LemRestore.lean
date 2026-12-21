-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Data.Fintype.Perm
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
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.LaneF.ParticleEnergyTrunc
public import KineticRiesz.Frozen.LaneF.RestoreQ
public import KineticRiesz.Frozen.LaneF.RestoreR
public import KineticRiesz.Frozen.LaneF.VlasovEnergyTrunc
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.VlasovEnergyFinite
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.kineticPart
public import KineticRiesz.Frozen.Shared.margLE
public import KineticRiesz.Frozen.Shared.particleEnergy
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.spatialDensityL
public import KineticRiesz.Frozen.Shared.vlasovEnergy
public import KineticRiesz.Impl.LaneF.LemRestore

/-!
# Frozen theorem `KineticRiesz.LaneF.lem_restore` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.4944-4959)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- Lemma 4.4 (lem:restore, l.4944-4959). The entropy sandwich is stated in `ℝ≥0∞` without `toReal`
(R-1): `H(Q_k) ≤ (1-γ) H(P̄_k) + kγ log(1/γ)` and `(1-γ) H(P̄_k) ≤ H(Q_k) + h(γ)`, equivalent to the
source's two-sided real inequality under its proviso that `H(P̄_k|f^k)` is finite. -/
theorem lem_restore (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (f : Phase d → ℝ) (hf : IsProbDensity f)
    (hρ : ∃ Mρ : ℝ≥0∞, Mρ < ⊤ ∧ ∀ᵐ x : Pos d, spatialDensityL f x ≤ Mρ)
    (hkin : kineticPart f < ⊤) :
    (∀ N (h1 : 1 ≤ N) (P : Measure (Config d N)) (γ : ℝ),
      IsSymmetric P → 0 < γ → γ < 1 → P univ = ENNReal.ofReal (1 - γ) →
      P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f →
      (restoreQ h1 f P γ).map (fun Z => Z ⟨0, h1⟩) = densMeas f ∧
      ∀ k (hk1 : 1 ≤ k) (hk : k ≤ N),
        InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k) ≠ ⊤ →
        InformationTheory.klDiv (margLE k hk (restoreQ h1 f P γ)) (prodLaw f k) ≤
            ENNReal.ofReal (1 - γ) *
              InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k)
            + ENNReal.ofReal (k * γ * Real.log (1 / γ)) ∧
        ENNReal.ofReal (1 - γ) *
            InformationTheory.klDiv (margLE k hk ((ENNReal.ofReal (1 - γ))⁻¹ • P)) (prodLaw f k) ≤
          InformationTheory.klDiv (margLE k hk (restoreQ h1 f P γ)) (prodLaw f k)
            + ENNReal.ofReal (Real.binEntropy γ)) ∧
    (VlasovEnergyFinite s f → ∀ ε : ℝ≥0∞, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ N (h1 : 1 ≤ N) (P : Measure (Config d N)) (γ : ℝ),
        IsSymmetric P → 0 < γ → γ < 1 → P univ = ENNReal.ofReal (1 - γ) →
        P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f → γ < γ₀ →
        ENNReal.ofReal γ * ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f|
          ∂(Measure.pi fun _ : Fin N => restoreR h1 f P γ) ≤ ε) ∧
    (s = 0 → ∀ L : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ N (h1 : 1 ≤ N) (P : Measure (Config d N)) (γ : ℝ),
        IsSymmetric P → 0 < γ → γ < 1 → P univ = ENNReal.ofReal (1 - γ) →
        P.map (fun Z => Z ⟨0, h1⟩) ≤ densMeas f → γ < γ₀ →
        ENNReal.ofReal γ * ∫⁻ Z, ENNReal.ofReal |particleEnergyTrunc L Z - vlasovEnergyTrunc L f|
          ∂(Measure.pi fun _ : Fin N => restoreR h1 f P γ) ≤ ε) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneF.lem_restore d s hd hs0 hs f hf hρ hkin
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz.LaneF
-- FROZEN_ANCHOR_SUFFIX_END
