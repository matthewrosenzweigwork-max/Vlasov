module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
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
public import KineticRiesz.Frozen.LaneE.IsMultiTimeExtension
public import KineticRiesz.Frozen.Shared.IsVlasovTwoTimeFlowOn
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.vlasovTStar
public import KineticRiesz.Ext.KRField.FullField
public import KineticRiesz.Ext.KRDJ.C4
public import KineticRiesz.Frozen.LaneE.PhaseE
public import KineticRiesz.Frozen.LaneE.Hq
public import KineticRiesz.Frozen.LaneE.RealTest
public import KineticRiesz.Frozen.LaneE.Pairing
public import KineticRiesz.Frozen.LaneE.BackwardSolves
public import KineticRiesz.Frozen.LaneE.EmpFluct
public import KineticRiesz.Frozen.LaneE.ConfigFluct
public import KineticRiesz.Frozen.LaneE.InitFluct
public import KineticRiesz.Frozen.LaneE.FluctCov

/-! The full frozen fluctuation theorem with the same limiting field
for duality extensions at every allowed time list. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace KineticRiesz.Impl.LaneE
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

theorem thm_fluct {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (s CK : ℝ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (Q : (N : ℕ) → Measure (Config d N)) [∀ N, IsProbabilityMeasure (Q N)]
    (hQ : ContiguousTo Q (fun N => prodLaw f₀ N))
    (hinit : ∀ (m : ℕ) (g : Fin m → Phase d → ℝ),
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) → (∀ k, HasCompactSupport (g k)) →
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
        (Y : Ω₀ → (Fin m → ℝ)),
        TendstoInDistribution (fun N Z k => initFluct f₀ N (g k) Z) atTop Y Q P₀)
    (q : ℝ) (hq : (d : ℝ) < q) :
    ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
    ∃ Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d,
      IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf ∧
      (∀ Z', IsVlasovTwoTimeFlowOn K T (fun t => f t) Z' → Z' = Zf) ∧
    ∃ ζN : (N : ℕ) → Config d N → C(Icc (0 : ℝ) T, Hq d q),
      (∀ N Z t φ, ((ζN N Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T N Z t φ) ∧
    ∃ ηN : (N : ℕ) → Icc (0 : ℝ) T → Config d N → Hq d q,
      (∀ N t, Continuous (ηN N t)) ∧
      (∀ N t Z φ, ((ηN N t Z : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = configFluct f N t Z φ) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ζ : Ω → C(Icc (0 : ℝ) T, Hq d q)),
      -- C1
      TendstoInDistribution ζN atTop ζ Q P ∧
      -- C2
      (∀ (t : Icc (0 : ℝ) T) (g : Phase d → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
          (hgc : HasCompactSupport g),
        ∃ G : Icc (0 : ℝ) t → Phase d → ℝ, BackwardSolves K T (fun t => f t) Zf t g G ∧
          (∀ G', BackwardSolves K T (fun t => f t) Zf t g G' → G' = G) ∧
          (∃ u : ℕ → Phase d → ℝ, (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j)) ∧
            (∀ j, HasCompactSupport (u j)) ∧
            Tendsto (fun j => eLpNorm (fun z => u j z - G ⟨0, le_rfl, t.2.1⟩ z) 2 (densMeas f₀))
              atTop (𝓝 0)) ∧
          ∀ (u : ℕ → Phase d → ℝ) (hu : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u j))
            (huc : ∀ j, HasCompactSupport (u j)),
            Tendsto (fun j => eLpNorm (fun z => u j z - G ⟨0, le_rfl, t.2.1⟩ z) 2 (densMeas f₀))
              atTop (𝓝 0) →
            TendstoInMeasure P
              (fun j ω => pairing ((ζ ω ⟨0, le_rfl, T.2⟩ : Hq d q) : 𝓢'(PhaseE d, ℂ))
                (realTest (u j) (hu j) (huc j)))
              atTop
              (fun ω => pairing ((ζ ω t : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest g hg hgc))) ∧
      -- C3 (i.i.d. data)
      ((∀ N, Q N = prodLaw f₀ N) →
        ∀ (m : ℕ) (t : Fin m → Icc (0 : ℝ) T) (g : Fin m → Phase d → ℝ)
          (hg : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) (hgc : ∀ k, HasCompactSupport (g k)),
          ∃ G : (k : Fin m) → Icc (0 : ℝ) (t k) → Phase d → ℝ,
            (∀ k, BackwardSolves K T (fun t => f t) Zf (t k) (g k) (G k) ∧
              ∀ G', BackwardSolves K T (fun t => f t) Zf (t k) (g k) G' → G' = G k) ∧
            (Matrix.of fun k l =>
              fluctCov f₀ (G k ⟨0, le_rfl, (t k).2.1⟩) (G l ⟨0, le_rfl, (t l).2.1⟩)).PosSemidef ∧
            P.map (fun ω => WithLp.toLp 2 (fun k =>
                pairing ((ζ ω (t k) : Hq d q) : 𝓢'(PhaseE d, ℂ)) (realTest (g k) (hg k) (hgc k)))) =
              multivariateGaussian 0 (Matrix.of fun k l =>
                fluctCov f₀ (G k ⟨0, le_rfl, (t k).2.1⟩) (G l ⟨0, le_rfl, (t l).2.1⟩))) ∧
      -- C4 (DJ26b Def. B.1 extensions, same ζ)
      (∀ (F0 : (N : ℕ) → Config d N → ℝ) (F : (N : ℕ) → ℝ → Config d N → ℝ)
          (Γ : (N : ℕ) → (m : ℕ) → (Fin m → ℝ) → Measure (Fin m → Config d N)),
        (∀ N, Q N = volume.withDensity (fun Z => ENNReal.ofReal (F0 N Z))) →
        (∀ N, IsMultiTimeExtension K (F0 N) (F N) (Γ N)) →
        ∀ (m : ℕ) (t : Fin m → Icc (0 : ℝ) T), 1 ≤ m → StrictMono t →
          ∀ φ : BoundedContinuousFunction (Fin m → Hq d q) ℝ,
            Tendsto (fun N => ∫ Y, φ (fun j => ηN N (t j) (Y j)) ∂(Γ N m (fun j => (t j : ℝ))))
              atTop (𝓝 (∫ ω, φ (fun j => ζ ω (t j)) ∂P))) :=
  by
  obtain ⟨f, Φ, hsol, hu, Zf, hZ, hZu, ζN, hζ, ηN, hc, hη, Ω, mΩ, P, hP, ζ, hconv, h2, h3⟩ :=
    field_through_c3 hd K hK2 s CK hs hKb hr w f₀ hw hf T hT0 hT Q hQ hinit q hq
  refine ⟨f, Φ, hsol, hu, Zf, hZ, hZu, ζN, hζ, ηN, hc, hη, Ω, mΩ, P, hP, ζ,
    hconv, h2, h3, ?_⟩
  have hT' : ENNReal.ofReal T < vlasovTStar K w f₀ := by simpa using hT
  obtain ⟨_, _, _, _, hmain⟩ := KineticRiesz.thm_main hd K s hs hK2 CK hKb hr w f₀ hw hf
    T hT0 hT' Q (fun _ => inferInstance) hQ
  have hbreak : Tendsto (fun N => Q N {z | ¬ SurvivesOn (newtonField K) T z}) atTop (𝓝 0) :=
    (hmain (fun N => ((N:ℝ)-1)⁻¹) (Or.inl rfl)).1
  intro F0 F Γ hQ0 hΓ m t hm hmono φ
  exact dj_extension hK2 hKb hs hζ hc hη hbreak hconv F0 F Γ hQ0 hΓ m t hm hmono φ

#print axioms thm_fluct
end KineticRiesz.Impl.LaneE
