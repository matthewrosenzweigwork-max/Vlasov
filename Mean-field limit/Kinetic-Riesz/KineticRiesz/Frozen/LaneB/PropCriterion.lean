-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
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
public import KineticRiesz.Frozen.Shared.logDerivAlong
public import KineticRiesz.Frozen.Shared.margLE
public import KineticRiesz.Frozen.Shared.newtonField
public import KineticRiesz.Frozen.Shared.pairField
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.Shared.prodDensity
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.vlasovTStar
public import KineticRiesz.Impl.LaneB.PropCriterion

/-!
# Frozen theorem `KineticRiesz.prop_criterion` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.954-969)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz
variable {d : ℕ}

/-- prop:criterion (l.954-969). Under the hypotheses of thm:main (R-6b amended template, as in
`thm_main`), if for every integer `m ≥ 1` there are nonnegative locally Lipschitz `Q_{N,m}` on
`[0,T] × 𝔻^N` with `e^{-m} P_t ≤ Q_{N,m}(t) ≤ e^m P_t` and eq:criterion (`D_N` along eq:newton,
including `∂_t`, set to `0` on `{Q = 0}`), with `A, B ≥ 1` independent of `m, N`, then the conclusions
of thm:main hold (both normalizations), and for eq:newton the time integral of any nonnegative
Borel `G_N` along the particle path tends to zero in `Q_N`-probability whenever
`∫_0^T 𝔼_t G_N dt → 0`. `m : ℕ` (E, P2); TV is `etvDist` (unhalved, l.682; R-1/R-F5 amended). -/
theorem prop_criterion (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (Q : (N : ℕ) → Measure (Config d N)) (hQ1 : ∀ N, IsProbabilityMeasure (Q N))
    (hQ : ContiguousTo Q (prodLaw f₀)) :
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d,
      IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
      ((∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
        ∃ Qm : (N : ℕ) → ℝ → Config d N → ℝ,
          (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ Qm N t Z) ∧
          (∀ N, LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ univ)
            (fun p : ℝ × Config d N => Qm N p.1 p.2)) ∧
          (∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ Z,
            Real.exp (-(m : ℝ)) * prodDensity (f t) Z ≤ Qm N t Z ∧
              Qm N t Z ≤ Real.exp (m : ℝ) * prodDensity (f t) Z) ∧
          limsup (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z,
              ENNReal.ofReal (|logDerivAlong (newtonField K) (Qm N) t Z| - A * m)
                ∂(prodLaw (f t) N)) atTop ≤ ENNReal.ofReal (B * Real.exp (-6 * (m : ℝ)))) →
      (∀ κ : ℕ → ℝ, ((κ = fun N : ℕ => ((N : ℝ) - 1)⁻¹) ∨ (κ = fun N : ℕ => (N : ℝ)⁻¹)) →
        Tendsto (fun N => Q N {Z | ¬ SurvivesOn (pairField (κ N) K) T Z}) atTop (𝓝 0) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
            ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField (κ N) K) T Z t i)
              (Φ t (Z i))}) atTop (𝓝 0)) ∧
        ((∀ N : ℕ, ∀ t : Icc (0 : ℝ) T,
            AEMeasurable (fun Z => particlePath (pairField (κ N) K) T Z t) (Q N)) ∧
          ∀ tN : ℕ → Icc (0 : ℝ) T,
          ContiguousTo (fun N => lawAt (pairField (κ N) K) T (Q N) (tN N))
            (fun N => prodLaw (f (tN N)) N)) ∧
        ((∀ N, IsSymmetric (Q N)) → ∀ k : ℕ → ℕ, (∀ N, 1 ≤ k N) →
          Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 0) →
          ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : k N ≤ N, ∀ t : Icc (0 : ℝ) T,
            etvDist (margLE (k N) hk (lawAt (pairField (κ N) K) T (Q N) t))
              (prodLaw (f t) (k N)) ≤ ε)) ∧
      (∀ G : (N : ℕ) → ℝ × Config d N → ℝ, (∀ N, Measurable (G N)) → (∀ N p, 0 ≤ G N p) →
        Tendsto (fun N => ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ Z, ENNReal.ofReal (G N (t, Z))
          ∂(prodLaw (f t) N)) atTop (𝓝 0) →
        ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ ∫⁻ t in Icc (0 : ℝ) T,
            (if h : t ∈ Icc (0 : ℝ) T then
              ENNReal.ofReal (G N (t, particlePath (newtonField K) T Z ⟨t, h⟩))
            else 0)}) atTop (𝓝 0))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneB.prop_criterion hd K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT0 hT Q hQ1 hQ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz
-- FROZEN_ANCHOR_SUFFIX_END
