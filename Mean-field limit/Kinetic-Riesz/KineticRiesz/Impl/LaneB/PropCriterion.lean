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
public import KineticRiesz.Impl.LaneE.CriterionConseq
public import KineticRiesz.Impl.LaneE.CriterionR0
public import KineticRiesz.Impl.LaneE.CriterionPath
public import KineticRiesz.Impl.LaneE.CriterionNormalization
public import KineticRiesz.Impl.LaneE.CriterionC4
public import KineticRiesz.Impl.LaneE.CriterionSymm

/-!
# Provider for `KineticRiesz.prop_criterion` (prop:criterion, l.954-969; proof l.970-1103), lane E

The statement below is the frozen statement of `KineticRiesz.prop_criterion`
(staging/KineticRiesz/Frozen/LaneB/PropCriterion.lean, anchor laneb.prop_criterion_v1), copied byte for byte
between `theorem` and `:=`. Clauses:
* R0 (existence and uniqueness on `[0,T]`): `Criterion.criterion_R0`.
* κ = 1/(N-1): C1 `criterion_C1`, C2 B's `criterion_path` (its `hsurv`/`htime` premises are C1 and C6 proved here,
  `huniq` is `survivesUniquelyOn_iff`), C3 `aemeasurable_particlePath` and `criterion_C3`, C4
  `tv_clause_of_contiguity`.
* κ = 1/N: F's `criterion_normalization`, whose premise `hN1` is the κ = 1/(N-1) package above for every
  probability `Q'` contiguous to `P_0`; C4 again by `tv_clause_of_contiguity`.
* C6 (eq:newton): `criterion_C6`.
-/

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Impl.LaneB
variable {d : ℕ}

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
            else 0)}) atTop (𝓝 0))) := by
  obtain ⟨f, Φ, hsol, hfΦ⟩ := KineticRiesz.Impl.LaneE.Criterion.criterion_R0 hd K s hs0 hKreg CK hK hrange w f₀ hw T hT
  refine ⟨f, Φ, hsol, hfΦ, ?_⟩
  rintro ⟨A, B, hA1, hB1, hm⟩
  have huniq : ∀ (N : ℕ) (Z : Config d N),
      SurvivesOn (newtonField K) T Z → SurvivesUniquelyOn (newtonField K) T Z := fun N Z h =>
    (KineticRiesz.Impl.LaneE.Criterion.survivesUniquelyOn_iff (((N : ℝ) - 1)⁻¹) hKreg hK hs0 T Z).2 h
  have pack : ∀ Q' : (N : ℕ) → Measure (Config d N), ContiguousTo Q' (prodLaw f₀) →
      Tendsto (fun N => Q' N {Z | ¬ SurvivesOn (pairField (((N : ℝ) - 1)⁻¹) K) T Z}) atTop (𝓝 0) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q' N {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField (((N : ℝ) - 1)⁻¹) K) T Z t i)
            (Φ t (Z i))}) atTop (𝓝 0)) ∧
      (∀ tN : ℕ → Icc (0 : ℝ) T,
        ContiguousTo (fun N => lawAt (pairField (((N : ℝ) - 1)⁻¹) K) T (Q' N) (tN N))
          (fun N => prodLaw (f (tN N)) N)) ∧
      ∀ (N : ℕ) (t : Icc (0 : ℝ) T),
        AEMeasurable (fun Z => particlePath (pairField (((N : ℝ) - 1)⁻¹) K) T Z t) (Q' N) := by
    intro Q' hQ'
    have hC1 := KineticRiesz.Impl.LaneE.Criterion.criterion_C1 hd hKreg hK hs0 hw hf₀ hT0.le hsol
      (fun N => ((N : ℝ) - 1)⁻¹) hA1 hB1 hm Q' hQ'
    have hC6 := KineticRiesz.Impl.LaneE.Criterion.criterion_C6 hd hKreg hK hs0 hw hf₀ hT0.le hsol
      (fun N => ((N : ℝ) - 1)⁻¹) hA1 hB1 hm Q' hQ'
    have hC2 := KineticRiesz.Impl.LaneE.Criterion.criterion_path hd K s hs0 hKreg CK hK hrange w f₀
      hw hf₀ T hT0 f Φ hsol Q' huniq hC1 (fun G hG _ hG0 ε hε => hC6 G hG hG0 ε hε)
    exact ⟨hC1, hC2, fun tN => KineticRiesz.Impl.LaneE.Criterion.criterion_C3 hd hKreg hK hs0 hw hf₀
      hT0.le hsol (fun N => ((N : ℝ) - 1)⁻¹) hA1 hB1 hm Q' hQ' tN, fun N t =>
      KineticRiesz.Impl.LaneE.Criterion.aemeasurable_particlePath (((N : ℝ) - 1)⁻¹) hKreg hK hs0
        hT0.le (Q' N) t⟩
  have hM1 : ∀ (N : ℕ) (t : Icc (0 : ℝ) T),
      AEMeasurable (fun Z => particlePath (pairField ((N : ℝ)⁻¹) K) T Z t) (Q N) := fun N t =>
    KineticRiesz.Impl.LaneE.Criterion.aemeasurable_particlePath ((N : ℝ)⁻¹) hKreg hK hs0 hT0.le
      (Q N) t
  obtain ⟨hD1, hD2, hD3⟩ := KineticRiesz.Impl.LaneE.Criterion.criterion_normalization hd K s hs0
    hKreg CK hK hrange w f₀ hw hf₀ T hT0 hT f Φ hsol (fun Q' _ hQ' => pack Q' hQ') Q hQ1 hQ hM1
  have hft : ∀ t ∈ Icc (0 : ℝ) T, IsProbabilityMeasure (densMeas (f t)) := fun t ht =>
    KineticRiesz.Impl.LaneE.Criterion.densMeas_isProbabilityMeasure_of_sol hf₀ hsol ht
  refine ⟨fun κ hκ => ?_, ?_⟩
  · rcases hκ with rfl | rfl
    · obtain ⟨hC1, hC2, hC3, hM⟩ := pack Q hQ
      exact ⟨hC1, hC2, ⟨hM, hC3⟩,
        KineticRiesz.Impl.LaneE.Criterion.tv_clause_of_contiguity
          (fun N => pairField (((N : ℝ) - 1)⁻¹) K)
          (fun N => KineticRiesz.Impl.LaneE.Criterion.pairField_equivariant _ K) hT0.le Q hQ1 f hft
          hM hC3⟩
    · exact ⟨hD1, hD2, ⟨hM1, hD3⟩,
        KineticRiesz.Impl.LaneE.Criterion.tv_clause_of_contiguity (fun N => pairField ((N : ℝ)⁻¹) K)
          (fun N => KineticRiesz.Impl.LaneE.Criterion.pairField_equivariant _ K) hT0.le Q hQ1 f hft
          hM1 hD3⟩
  · intro G hG _ hG0 ε hε
    exact KineticRiesz.Impl.LaneE.Criterion.criterion_C6 hd hKreg hK hs0 hw hf₀ hT0.le hsol
      (fun N => ((N : ℝ) - 1)⁻¹) hA1 hB1 hm Q hQ G hG hG0 ε hε

end KineticRiesz.Impl.LaneB
