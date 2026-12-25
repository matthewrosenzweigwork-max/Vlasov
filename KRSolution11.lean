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
theorem thm_tagged : TaggedStatement :=
  by
    unfold TaggedStatement
    first | exact KineticRiesz.thm_tagged | (intro d hd K hK2 s CK hs hKb hr w f₀ hw hf T hT0 hT k m tν htν q hq; simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.thm_tagged <;> assumption)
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
theorem prop_criterion : CriterionStatement :=
  by
    unfold CriterionStatement
    first | exact KineticRiesz.prop_criterion | (intro d hd K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT0 hT Q hQ1 hQ; first | (apply KineticRiesz.prop_criterion <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.prop_criterion <;> assumption))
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
theorem thm_main : MainStatement :=
  by
    unfold MainStatement
    first | exact KineticRiesz.thm_main | (intro d hd K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT0 hT Q hQ1 hQ; first | (apply KineticRiesz.thm_main <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.thm_main <;> assumption))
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
theorem thm_main_easy_implies_length : EasyImpliesLengthStatement :=
  by
    unfold EasyImpliesLengthStatement
    first | exact KineticRiesz.thm_main_easy_implies_length | (intro d w f₀ hw hf₀; first | (apply KineticRiesz.thm_main_easy_implies_length <;> assumption) | (simp only [PalomarKR11.weighted_iff, PalomarKR11.tstar_eq] at *; apply KineticRiesz.thm_main_easy_implies_length <;> assumption))
end PalomarKR11
end
end
