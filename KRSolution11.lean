module
public import KRStatements11
public import KineticRiesz.Frozen.LaneE.ProdLawIsProbabilityMeasure
public import KineticRiesz.Frozen.LaneE.StandardBorelTagSpace
public import KineticRiesz.Frozen.LaneE.BorelSpaceTagSpace
public import KineticRiesz.Frozen.LaneE.SecondCountableTagSpace
public import KineticRiesz.Frozen.LaneE.ThmTagged
public import KineticRiesz.Frozen.LaneE.ExistsIsSmoothTruncation
public import KineticRiesz.Frozen.LaneB.PropCriterion
public import KineticRiesz.Frozen.LaneC.ThmMain
public import KineticRiesz.Frozen.LaneC.ThmMainEasyImpliesLength

/- Keep typeclass search on the independent copied statement surface; the original theorem proofs are still imported unchanged. -/
attribute [-instance] KineticRiesz.Fluct.lpOneMeasurableSpace KineticRiesz.Fluct.standardBorel_tagSpace KineticRiesz.Fluct.borelSpace_tagSpace KineticRiesz.Fluct.secondCountable_tagSpace


section
set_option autoImplicit false
public section
namespace PalomarKR11
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem weighted_iff {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ) (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsWeightedCharSol K w f₀ T f Φ ↔ KineticRiesz.IsWeightedCharSol K w f₀ T f Φ := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩; exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩; exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩

end PalomarKR11
end
end
section
set_option autoImplicit false
public section
open MeasureTheory
namespace PalomarKR11
/-- R-E6: `P_0 = f₀^{⊗N}` is a probability measure (proved from eq:length's "probability density"). -/
theorem prodLaw_isProbabilityMeasure {d : ℕ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (N : ℕ) : IsProbabilityMeasure (prodLaw f₀ N) :=
  by
    first | exact KineticRiesz.prodLaw_isProbabilityMeasure | (apply KineticRiesz.prodLaw_isProbabilityMeasure <;> assumption) | (simp only [PalomarKR11.weighted_iff] at *; apply KineticRiesz.prodLaw_isProbabilityMeasure <;> assumption)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `TagSpace` is standard Borel (thm:tagged's `condDistrib`). -/
theorem Fluct.standardBorel_tagSpace (d : ℕ) (T : ℝ) (m : ℕ) :
    StandardBorelSpace (TagSpace d T m) :=
  by
    first | exact KineticRiesz.Fluct.standardBorel_tagSpace | (apply KineticRiesz.Fluct.standardBorel_tagSpace <;> assumption) | (simp only [PalomarKR11.weighted_iff] at *; apply KineticRiesz.Fluct.standardBorel_tagSpace <;> assumption)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `TagSpace` carries its Borel σ-algebra. -/
theorem Fluct.borelSpace_tagSpace (d : ℕ) (T : ℝ) (m : ℕ) : BorelSpace (TagSpace d T m) :=
  by
    first | exact KineticRiesz.Fluct.borelSpace_tagSpace | (apply KineticRiesz.Fluct.borelSpace_tagSpace <;> assumption) | (simp only [PalomarKR11.weighted_iff] at *; apply KineticRiesz.Fluct.borelSpace_tagSpace <;> assumption)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
/-- `TagSpace` is second countable (product laws in thm:tagged's T1). -/
theorem Fluct.secondCountable_tagSpace (d : ℕ) (T : ℝ) (m : ℕ) :
    SecondCountableTopology (TagSpace d T m) :=
  by
    first | exact KineticRiesz.Fluct.secondCountable_tagSpace | (apply KineticRiesz.Fluct.secondCountable_tagSpace <;> assumption) | (simp only [PalomarKR11.weighted_iff] at *; apply KineticRiesz.Fluct.secondCountable_tagSpace <;> assumption)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR11
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem tstar_eq {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    vlasovTStar K w f₀ = KineticRiesz.vlasovTStar K w f₀ := by
  simp only [vlasovTStar, KineticRiesz.vlasovTStar, PalomarKR11.weighted_iff]

end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace PalomarKR11
open Fluct
theorem thm_tagged {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (s CK : ℝ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (k m : ℕ) (tν : Fin m → ℝ) (htν : ∀ ν, tν ν ∈ Icc (0 : ℝ) T)
    (q : ℝ) (hq : (d : ℝ) < q) :
    letI := fun N => taggedProdProbability hf.1 N
    ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
    ∃ Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d,
      IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf ∧
      (∀ Z', IsVlasovTwoTimeFlowOn K T (fun t => f t) Z' → Z' = Zf) ∧
    ∃ ζN : (n : ℕ) → Config d (k + n) → C(Icc (0 : ℝ) T, Hq d q),
      (∀ n Z t φ, ((ζN n Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T (k + n) Z t φ) ∧
    ∃ devN : (n : ℕ) → Config d (k + n) → Fin k → TagSpace d T m,
      (∀ n Z i (t : Icc (0 : ℝ) T), (devN n Z i).1 t =
        open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
          Real.sqrt (k + n : ℕ) • ((particlePath (newtonField K) T Z t (Fin.castAdd n i)).1 -
            (Zf t ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).1) else 0) ∧
      (∀ n Z i, ((devN n Z i).2.1 : ℝ → Pos d) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
        fun t => open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
          Real.sqrt (k + n : ℕ) •
            ((particlePath (newtonField K) T Z (clampT T t) (Fin.castAdd n i)).2 -
              (Zf (clampT T t) ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).2) else 0) ∧
      (∀ n Z i ν, (devN n Z i).2.2 ν =
        open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
          Real.sqrt (k + n : ℕ) •
            ((particlePath (newtonField K) T Z (clampT T (tν ν)) (Fin.castAdd n i)).2 -
              (Zf (clampT T (tν ν)) ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).2) else 0) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z0 : Ω → Fin k → Phase d) (ζ : Ω → C(Icc (0 : ℝ) T, Hq d q))
      (ab : Ω → Fin k → TagSpace d T m),
      -- T1
      TendstoInDistribution (fun n Z => ((fun i => Z (Fin.castAdd n i)), ζN n Z, devN n Z)) atTop
        (fun ω => (Z0 ω, ζ ω, ab ω)) (fun n => prodLaw f₀ (k + n)) P ∧
      -- T2
      IndepFun ζ Z0 P ∧
      -- T4
      (∀ᵐ ω ∂P, IsGaussian (condDistrib ab Z0 P (Z0 ω)) ∧
        ∀ L : StrongDual ℝ (Fin k → TagSpace d T m), ∫ x, L x ∂(condDistrib ab Z0 P (Z0 ω)) = 0) ∧
      -- T5, first identity
      (∀ᵐ ω ∂P, ∀ i (t : Icc (0 : ℝ) T),
        (ab ω i).1 t = ∫ u in (0 : ℝ)..t, ((ab ω i).2.1 : ℝ → Pos d) u) ∧
      -- T3 + T5, second identity
      ∀ (χ : Pos d → ℝ) (_ : IsRadialCutoff χ) (ψ : Phase d → ℝ) (_ : IsPhaseCutoff ψ)
        (Kl : ℕ → Pos d → Pos d) (_ : IsSmoothTruncation K χ Kl)
        (φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)) (_ : IsTestFamily ψ Kl φ) (i : Fin k),
        (∀ n (R : ℝ), 0 < R → ∀ᵐ ω ∂P, IntervalIntegrable (fun u => (WithLp.toLp 2 (fun c =>
            pairing ((ζ ω (clampT T u) : Hq d q) : 𝓢'(PhaseE d, ℂ))
              (φ n R (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1 c)) : Pos d))
            volume 0 T) ∧
        (∀ᵐ ω ∂P, IntervalIntegrable (fun u =>
            fderiv ℝ (vlasovForce K (f (clampT T u)))
              (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1
              ((ab ω i).1 (clampT T u))) volume 0 T) ∧
        ∃ Y : ℕ → Ω → VelSpace d T m,
          (∀ n, ∀ ε > (0 : ℝ), Tendsto (fun R : ℝ => P {ω | ENNReal.ofReal ε ≤ starDist tν
              (fun t => ∫ u in (0 : ℝ)..t, (WithLp.toLp 2 (fun c =>
                pairing ((ζ ω (clampT T u) : Hq d q) : 𝓢'(PhaseE d, ℂ))
                  (φ n R (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1 c)) : Pos d))
              (Y n ω)}) atTop (𝓝 0)) ∧
          ∀ ε > (0 : ℝ), Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤ starDist tν
              (fun t => ∫ u in (0 : ℝ)..t,
                fderiv ℝ (vlasovForce K (f (clampT T u)))
                  (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1
                  ((ab ω i).1 (clampT T u)))
              ((ab ω i).2 - Y n ω)}) atTop (𝓝 0) :=
  by
    first | exact KineticRiesz.thm_tagged | (apply KineticRiesz.thm_tagged <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.thm_tagged <;> assumption)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open Set
namespace PalomarKR11
open Fluct
/-- Every admissible radial cutoff admits a smooth truncation of the given kernel. -/
theorem exists_isSmoothTruncation {d : ℕ} {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hKb : KernelBounds s CK K) {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) :
    ∃ Kl : ℕ → Pos d → Pos d, IsSmoothTruncation K χ Kl :=
  by
    first | exact KineticRiesz.exists_isSmoothTruncation | (apply KineticRiesz.exists_isSmoothTruncation <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.exists_isSmoothTruncation <;> assumption)
end PalomarKR11
end
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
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
  by
    first | exact KineticRiesz.prop_criterion | (apply KineticRiesz.prop_criterion <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.prop_criterion <;> assumption)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
variable {d : ℕ}
/-- v3 anchor 1: thm:main (l.233-266), R-6b (amended) form. -/
theorem thm_main (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (Q : (N : ℕ) → Measure (Config d N)) (hQ1 : ∀ N, IsProbabilityMeasure (Q N))
    (hQ : ContiguousTo Q (prodLaw f₀)) :
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d,
      IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
      ∀ κ : ℕ → ℝ, ((κ = fun N : ℕ => ((N : ℝ) - 1)⁻¹) ∨ (κ = fun N : ℕ => (N : ℝ)⁻¹)) →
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
              (prodLaw (f t) (k N)) ≤ ε) :=
  by
    first | exact KineticRiesz.thm_main | (apply KineticRiesz.thm_main <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.thm_main <;> assumption)
end PalomarKR11
end
end
section
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR11
variable {d : ℕ}
/-- v3 anchor 2: eq:easy ⇒ eq:length (proof l.856-899). -/
theorem thm_main_easy_implies_length (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w)
    (hf₀ : EasyHyp d w f₀) : IsLengthAdmissible w f₀ :=
  by
    first | exact KineticRiesz.thm_main_easy_implies_length | (apply KineticRiesz.thm_main_easy_implies_length <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.thm_main_easy_implies_length <;> assumption)
end PalomarKR11
end
end
