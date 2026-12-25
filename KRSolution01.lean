module
public import KRStatements01
public import KineticRiesz.Frozen.LaneE.ThmFluct
public import KineticRiesz.Frozen.LaneE.LinBackwardExistsUnique
public import KineticRiesz.Frozen.LaneE.KernelLocallyIntegrable
public import KineticRiesz.Frozen.LaneE.ExistsIsRadialCutoff
public import KineticRiesz.Frozen.LaneE.ExistsIsPhaseCutoff
public import KineticRiesz.Frozen.LaneE.ExistsIsTestFamily
public import KineticRiesz.Frozen.LaneE.ProdLawIsProbabilityMeasure

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PalomarKR01
private theorem weighted_iff {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsWeightedCharSol K w f₀ T f Φ ↔ KineticRiesz.IsWeightedCharSol K w f₀ T f Φ := by
  constructor
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
private theorem tstar_eq {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    vlasovTStar K w f₀ = KineticRiesz.vlasovTStar K w f₀ := by
  simp only [vlasovTStar, KineticRiesz.vlasovTStar, weighted_iff]
end PalomarKR01
end
end


section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
open Fluct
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
    first | exact KineticRiesz.thm_fluct | (apply KineticRiesz.thm_fluct <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.thm_fluct <;> assumption)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
open Fluct
/-- Internal node (well-posedness of eq:backlin, proof l.3237-3265). -/
theorem linBackward_existsUnique {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) (t : Icc (0 : ℝ) T) (g : Phase d → ℝ)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) :
    ∃! G : Icc (0 : ℝ) t → Phase d → ℝ, BackwardSolves K T (fun t => f t) Zf t g G :=
  by
    first | exact KineticRiesz.linBackward_existsUnique | (apply KineticRiesz.linBackward_existsUnique <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.linBackward_existsUnique <;> assumption)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
/-- X2 node: `K ∈ L¹_loc` under eq:K and eq:range (`1 + s < d`). -/
theorem kernel_locallyIntegrable {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) : LocallyIntegrable K :=
  by
    first | exact KineticRiesz.kernel_locallyIntegrable | (apply KineticRiesz.kernel_locallyIntegrable <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.kernel_locallyIntegrable <;> assumption)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
open Fluct
/-- N1 node. -/
theorem exists_isRadialCutoff (d : ℕ) : ∃ χ : Pos d → ℝ, IsRadialCutoff χ :=
  by
    first | exact KineticRiesz.exists_isRadialCutoff | (apply KineticRiesz.exists_isRadialCutoff <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.exists_isRadialCutoff <;> assumption)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
open Fluct
/-- N1 node. -/
theorem exists_isPhaseCutoff (d : ℕ) : ∃ ψ : Phase d → ℝ, IsPhaseCutoff ψ :=
  by
    first | exact KineticRiesz.exists_isPhaseCutoff | (apply KineticRiesz.exists_isPhaseCutoff <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.exists_isPhaseCutoff <;> assumption)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR01
open Fluct
/-- N1 node (φ-pinning family). -/
theorem exists_isTestFamily {d : ℕ} {ψ : Phase d → ℝ} (hψ : IsPhaseCutoff ψ)
    {Kl : ℕ → Pos d → Pos d} {χ : Pos d → ℝ} {K : Pos d → Pos d}
    (hKl : IsSmoothTruncation K χ Kl) :
    ∃ φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ), IsTestFamily ψ Kl φ :=
  by
    first | exact KineticRiesz.exists_isTestFamily | (apply KineticRiesz.exists_isTestFamily <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.exists_isTestFamily <;> assumption)
end PalomarKR01
end
end
end
section
set_option autoImplicit false
public section
open MeasureTheory
namespace PalomarKR01
/-- R-E6: `P_0 = f₀^{⊗N}` is a probability measure (proved from eq:length's "probability density"). -/
theorem prodLaw_isProbabilityMeasure {d : ℕ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (N : ℕ) : IsProbabilityMeasure (prodLaw f₀ N) :=
  by
    first | exact KineticRiesz.prodLaw_isProbabilityMeasure | (apply KineticRiesz.prodLaw_isProbabilityMeasure <;> assumption) | (simp only [PalomarKR01.weighted_iff, PalomarKR01.tstar_eq] at *; apply KineticRiesz.prodLaw_isProbabilityMeasure <;> assumption)
end PalomarKR01
end
end
