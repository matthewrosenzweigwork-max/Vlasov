module

public import KineticRiesz.Ext.KRField.Consume
public import KineticRiesz.Ext.KRFluct.Lin
public import KineticRiesz.Ext.KRFluct.PlaneMoment
public import KineticRiesz.Ext.FTime.Tight

/-! Line 3211 through C3 with the frozen scope. C4 is separate. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

theorem field_through_c3 {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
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
                fluctCov f₀ (G k ⟨0, le_rfl, (t k).2.1⟩) (G l ⟨0, le_rfl, (t l).2.1⟩))) := by
  refine c123_of_tightness_and_linearization hd K hK2 s CK hs hKb hr w f₀ hw hf T hT0 hT
    Q hQ hinit q hq ?_
  intro f Φ Zf hsol hZ hsurv
  exact ⟨plane_path_tight hd hK2 hs hKb hr hw hf hT0 hT hQ hsol hq
      (coefDeriv_moment hd hK2 hs hKb hr hw hf hsol hZ),
    linearization hd hK2 hs hKb hr hw hf hT0 hT hQ hsol hZ hq hsurv⟩

#print axioms field_through_c3
#check field_through_c3
end KineticRiesz.Pro.Fluct
