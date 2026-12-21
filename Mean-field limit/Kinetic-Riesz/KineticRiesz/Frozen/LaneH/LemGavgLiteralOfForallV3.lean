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
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.LaneH.IsProbDens
public import KineticRiesz.Frozen.LaneH.IsUniqueSmoothSol
public import KineticRiesz.Frozen.LaneH.FCirc
public import KineticRiesz.Frozen.LaneH.GZero
public import KineticRiesz.Frozen.LaneH.ParamLaw
public import KineticRiesz.Frozen.LaneH.RestrictDensity
public import KineticRiesz.Frozen.LaneH.RestrictRadius
public import KineticRiesz.Frozen.LaneH.SwapFirstTwo
public import KineticRiesz.Frozen.LaneH.SwapPhase
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.VlasovEnergyFinite
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Frozen.Shared.vlasovEnergy
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
public import KineticRiesz.Frozen.LaneG.TimeOne
public import KineticRiesz.Frozen.LaneG.IsCcProbDensity
public import KineticRiesz.Frozen.LaneG.DensLaw
public import KineticRiesz.Impl.LaneH.LemGavgLiteralOfForallV3

/-!
# Frozen theorem `KineticRiesz.LaneH.lem_gavg_literal_of_forall_v3` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex -)

FROZEN (proof copied verbatim from the candidate). Do not edit outside the proof region.
-/

set_option autoImplicit false
public section
namespace KineticRiesz.LaneH
open MeasureTheory Filter Topology InformationTheory KineticRiesz
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open KineticRiesz.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)

/-- composition witness: the ∀-packet form together with `lem_packet` yields the literal form (sorry-free body). -/
theorem lem_gavg_literal_of_forall_v3 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ G : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d, ∃ Uplus Uminus : Phase d → Pos d,
      ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0) ∧
      (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ) ∧
      (∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ))) ∧
      (∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)) ∧
      AEMeasurable Uplus (densMeas (G 0)) ∧ Integrable Uminus (densMeas (G 0)) ∧
      (densMeas (G 0)).map Uminus = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)) ∧
      ∫ z, Uminus z ∂(densMeas (G 0)) = 0 ∧
      Integrable (fun z => (Uminus z ⟨0, by omega⟩) ^ 2) (densMeas (G 0)) ∧
      Integrable (fun z => (Uminus z ⟨1, by omega⟩) ^ 2) (densMeas (G 0)) ∧
      ∫ z, (Uminus z ⟨0, by omega⟩) ^ 2 ∂(densMeas (G 0)) ≠
        ∫ z, (Uminus z ⟨1, by omega⟩) ^ 2 ∂(densMeas (G 0)) ∧
      ∀ positiveKind : Bool, ∀ c p : Pos d → ℝ,
      (∀ q ∈ ({c, p} : Set (Pos d → ℝ)), IsProbDens q ∧
        (∀ x y : Pos d, ‖x‖ = ‖y‖ → q x = q y) ∧
        (positiveKind = false → ContDiff ℝ ∞ q ∧ (∀ x, ‖x‖ < 1 → 0 < q x) ∧
            ∀ x, 1 ≤ ‖x‖ → q x = 0) ∧
        (positiveKind = true → ∃ κ : ℝ, ∀ x, q x = κ * Real.exp (-Real.sqrt (1 + ‖x‖ ^ 2)))) →
      ∀ D : ℝ, 1 / (d : ℝ) < D ∧ D < 1 / s →
      ∃ C₀ : ℝ → ℝ, (∀ η : ℝ, 0 < C₀ η) ∧
      -- (U) supports in a common compact K_η ⊆ {f° > 0} and the supremum bound C_{η,A} L^{d/s-1}
      (∀ η : ℝ, 0 < η → η < 1 → ∃ K : Set (Phase d), IsCompact K ∧
        K ⊆ {z | 0 < fCirc c p (G 0) Uminus z} ∧
        ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ CηA : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
          let h : ℝ := A * ℓ
          let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
            (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (C₀ η)
            (2 * restrictRadius positiveKind η + 1)
          IsProbabilityMeasure π ∧
          ∃ sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ,
            (∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero (G 0) ℓ ϖ) (-h) h (sol ϖ)) ∧
            Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
              sol q.1 q.2.1 q.2.2) ∧
            (∀ᵐ ϖ ∂π, tsupport (sol ϖ (-h)) ⊆ K ∧
               tsupport (fun z => sol ϖ h (swapPhase hd z)) ⊆ K) ∧
            (∀ᵐ ϖ ∂π, ∀ z, sol ϖ (-h) z ≤
                CηA * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z ∧
              sol ϖ h (swapPhase hd z) ≤
                CηA * (L : ℝ) ^ ((d : ℝ) / s - 1) * fCirc c p (G 0) Uminus z)) ∧
      -- (L) the iterated limits: η ↓ 0, then A → ∞, then L → ∞
      (∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
        ∃ A₀ : ℝ, 1 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          let ℓ : ℝ := (L : ℝ) ^ (-1 / s)
          let h : ℝ := A * ℓ
          let π := paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
            (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D)) (C₀ η)
            (2 * restrictRadius positiveKind η + 1)
          IsProbabilityMeasure π ∧
          ∃ sol : (Fin L → Pos d × Pos d) → ℝ → Phase d → ℝ,
            (∀ᵐ ϖ ∂π, IsUniqueSmoothSol s (gZero (G 0) ℓ ϖ) (-h) h (sol ϖ)) ∧
            Measurable (fun q : (Fin L → Pos d × Pos d) × Set.Icc (-h) h × Phase d =>
              sol q.1 q.2.1 q.2.2) ∧
            let g : (Fin L → Pos d × Pos d) × Bool → Phase d → ℝ := fun ϖ =>
              if ϖ.2 then (fun z => sol ϖ.1 h (swapPhase hd z)) else sol ϖ.1 (-h)
            let PL := π.prod (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
            VlasovEnergyFinite s (fCirc c p (G 0) Uminus) ∧
            (∀ᵐ ϖ ∂PL, VlasovEnergyFinite s (g ϖ)) ∧
            Measurable (fun ϖ => vlasovEnergy s (g ϖ)) ∧
            Measurable (fun ϖ => Measure.pi fun _ : Fin k => densMeas (g ϖ)) ∧
            (∀ z, ∫⁻ ϖ, ENNReal.ofReal (g ϖ z) ∂PL ≤ ENNReal.ofReal ((1 + ε) * fCirc c p (G 0) Uminus z)) ∧
            klDiv (PL.bind (fun ϖ => Measure.pi fun _ : Fin k => densMeas (g ϖ)))
              (prodLaw (fCirc c p (G 0) Uminus) k) ≤ ENNReal.ofReal ε ∧
            ∫⁻ ϖ, ‖vlasovEnergy s (g ϖ) - vlasovEnergy s (fCirc c p (G 0) Uminus)‖ₑ ∂PL ≤
              ENNReal.ofReal ε) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneH.lem_gavg_literal_of_forall_v3 d hd s hs hsd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz.LaneH
-- FROZEN_ANCHOR_SUFFIX_END
