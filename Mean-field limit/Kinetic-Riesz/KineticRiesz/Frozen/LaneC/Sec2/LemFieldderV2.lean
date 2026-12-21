-- FROZEN_ANCHOR_PREFIX_BEGIN
module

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
public import KineticRiesz.Exponents.Defs
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Frozen.Shared.IsVlasovTwoTimeFlowOn
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.LaneC.Sec2.DeltaK
public import KineticRiesz.Frozen.LaneC.Sec2.Eshift
public import KineticRiesz.Frozen.LaneC.Sec2.HitKind
public import KineticRiesz.Frozen.LaneC.Sec2.IsRadialCutoff
public import KineticRiesz.Frozen.LaneC.Sec2.IsScoreCutoff
public import KineticRiesz.Frozen.LaneC.Sec2.Ushift
public import KineticRiesz.Frozen.LaneC.Sec2.AAt
public import KineticRiesz.Frozen.LaneC.Sec2.DensAtN
public import KineticRiesz.Frozen.LaneC.Sec2.EtaStar
public import KineticRiesz.Frozen.LaneC.Sec2.HitDiff
public import KineticRiesz.Frozen.LaneC.Sec2.VDeriv
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.vlasovTStar
public import KineticRiesz.Impl.LaneC.LemFieldderV2

/-!
# Frozen theorem `KineticRiesz.LaneC.Sec2.lem_fieldder` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.2189-2197)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
open Classical in

/-- lem:fieldder v2 (FREEZE-9, Q-F30 fidelity re-freeze: position shift only in the third range) (l.2189-2197). `P_i = U_i^{ij}` in the second range, `E_i^{ij}(u)/τ`, `τ = t-u > 0`,
in the third. `I` is any hit (l.2140), `S_{ij} = σ_t[b](z_i)^{l_i} σ_t[b](z_j)^{l_j}` with
`0 ≤ l_i, l_j ≤ 2` (`l = 0` is the choice `S = 1`). Expectation under `P_t` (l.1216). -/
theorem lem_fieldder_v2 (hd : 2 ≤ d) (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (a₀ : Phase d → ℝ) (Ca : ℝ)
    (ha₀ : (∃ L : ℝ≥0, LipschitzWith L a₀) ∧ (∀ z, a₀ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, 0 < a₀ z ↔ 0 < f₀ z) ∧ (∀ z, 0 < f₀ z → f₀ z ≤ Ca * w z * a₀ z ^ 2) ∧
      (∀ᵐ z, 0 < f₀ z →
        a₀ z * ‖fderiv ℝ f₀ z‖ + a₀ z ^ 2 * ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ Ca * f₀ z) ∧
      IntegrableOn (fun z => f₀ z * a₀ z ^ (-(5 / 2 : ℝ))) {z | 0 < f₀ z})
    (T : ℝ≥0) (hT0 : 0 < (T : ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (ψ : ℝ → ℝ) (hψ : IsScoreCutoff ψ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ θ₁ > 0, ∀ e₂ xs : ℝ,
      (d = 2 → s ≤ e₂ ∧ 5 - Real.sqrt 22 - θ₁ < e₂ ∧ e₂ < 5 - Real.sqrt 22) →
      (5 ≤ d → 0 < xs ∧ xs < θ₁ ∧ s ≤ ((d : ℝ) - 1) / 2 - xs) →
    ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ e a c₀ c₁ c₂ : ℝ, IsTableRow d e₂ xs ε e a c₀ c₁ c₂ →
    ∃ κ₁ > 0, ∀ κ ∈ Ioo (0 : ℝ) κ₁,
    ∃ δ₁ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₁,
    ∃ h0bar > 0, ∀ h₀ ∈ Ioc (0 : ℝ) h0bar,
    ∃ rbar > 0, ∀ n₀ : ℕ, (2 : ℝ) ^ (-(n₀ : ℝ)) ≤ rbar →
    ∃ N₀ : ℕ, ∃ C : ℝ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ n : ℕ, n₀ ≤ n →
      (N : ℝ) ^ (-c₂) ≤ (2 : ℝ) ^ (-(n : ℝ)) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₀) →
      ∀ q m₀ : ℝ,
        IsParamsRow d xs c₀ c₁ (-Real.log ((2 : ℝ) ^ (-(n : ℝ))) / Real.log N) q m₀ →
      ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u ∈ Icc (max (t - h₀ * ((2 : ℝ) ^ (-(n : ℝ))) ^ a) 0) t,
        ((2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁) → u < t) →
      ∀ i j : Fin N, i ≠ j → ∀ kind : HitKind,
        (∀ ζ : ℝ, kind = (Sum.inr (Sum.inl ζ) : HitKind) → ζ ∈ Icc (0 : ℝ) 1) →
        (kind = (Sum.inr (Sum.inr ()) : HitKind) → (2 : ℝ) ^ (-(n : ℝ)) < (N : ℝ) ^ (-c₁)) →
      ∀ li lj : ℕ, li ≤ 2 → lj ≤ 2 →
        let r : ℝ := (2 : ℝ) ^ (-(n : ℝ))
        let r₀ : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
        let h : ℝ := h₀ * r ^ a
        let b : ℝ := bb d e κ N r
        let H : ℝ := if (N : ℝ) ^ (-c₁) ≤ r then (N : ℝ) ^ (-q) else h
        let M : ℝ := (N : ℝ) ^ (-m₀)
        let α : ℝ := alpha d e
        let Pf : Config d N → Pos d := fun Z =>
          if (N : ℝ) ^ (-c₁) ≤ r then Ushift K χ r₀ M δ H α f Zf Finset.univ Z i j t
          else (t - u)⁻¹ • Eshift K χ r₀ M δ H α f Zf Finset.univ Z i j t u
        (∀ᵐ Z ∂(densAtN f t N), ∀ k : Fin N,
          DifferentiableAt ℝ (fun v : Pos d => Pf (Function.update Z k ((Z k).1, v))) (Z k).2) ∧
        ∫⁻ Z, ENNReal.ofReal
            ((if ‖hitDiff K χ r₀ M δ H α f Zf Finset.univ kind Z i j t u‖ ≤ 2 * r then 1 else 0) *
              (aAt a₀ Zf t (Z i) + b)⁻¹ ^ li * (aAt a₀ Zf t (Z j) + b)⁻¹ ^ lj *
              ‖∑ k : Fin N, vDeriv Pf Z k (DeltaK K (f t) Z k)‖) ∂(densAtN f t N) ≤
          ENNReal.ofReal (C * r ^ d * (H ^ 2 * (N : ℝ) ^ (-etaStar d) +
            H ^ 2 / N * (r + (t - u)) ^ (-α) + 1 / N)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneC.lem_fieldder_v2 hd hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ a₀ Ca ha₀ T hT0 hT χ hχ ψ hψ f Φ hf Zf hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz.LaneC.Sec2
-- FROZEN_ANCHOR_SUFFIX_END
