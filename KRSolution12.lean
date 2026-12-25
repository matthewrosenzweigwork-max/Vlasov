module
public import KRStatements12
public import KineticRiesz.Frozen.LaneH.ThRound
public import KineticRiesz.Frozen.LaneH.ThRoundOddNPatch
public import KineticRiesz.Frozen.LaneA.CorGlobal

section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem smooth_ext_iff {d : ℕ} (s κ : ℝ) (G : ℝ → Pos d → Pos d) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSolExt s κ G f₀ a b f ↔ KineticRiesz.IsSmoothRieszSolExt s κ G f₀ a b f := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩

end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem smooth_iff {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSol s κ f₀ a b f ↔ KineticRiesz.IsSmoothRieszSol s κ f₀ a b f := by
  simp only [IsSmoothRieszSol, KineticRiesz.IsSmoothRieszSol, PalomarKR12.smooth_ext_iff]

end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
private theorem unique_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsUniqueSmoothSol s f₀ a b f ↔ KineticRiesz.LaneH.IsUniqueSmoothSol s f₀ a b f := by
  simp only [IsUniqueSmoothSol, KineticRiesz.LaneH.IsUniqueSmoothSol, PalomarKR12.smooth_iff]

end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- th:round (l.6912-6924); "along the even sizes" scopes eq:gap only (R-H4) -/
theorem th_round (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Pos d → ℝ,
      ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∫ x, φ x * spatialDensity (f 1) x = 1 ∧
      ∃ a₀ : ℝ, a₀ < 1 / d ∧ ∀ a : ℝ, a₀ < a → a < 1 / d →
        ∀ b : ℝ, 1 / d < b → b < (1 - a) / (d - 1) →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, ContDiff ℝ ∞ (Q N) ∧ IsProbDens (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
          InitCond f0 (lawSeq Q) ∧ EnergyCond s f0 (lawSeq Q) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → ∀ h : 0 < N,
            ∫ Z, φ (phaseAtOne s Z ⟨0, h⟩).1 ∂(lawSeq Q N) ≤ 1 / 2 + ε) ∧
          (∃ C : ℝ, ∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤
            ENNReal.ofReal (C * N * Real.log N)) ∧
          (∀ Iplus : Finset (Fin d), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            observedEntropy (roundX Iplus ((N : ℝ) ^ (-b))) (lawSeq Q N) f0 ≤ ENNReal.ofReal (ε * N) ∧
            observedEntropy (roundV Iplus ((N : ℝ) ^ (a - b))) (lawSeq Q N) f0 ≤ ENNReal.ofReal (ε * N)) :=
  by
    first | exact KineticRiesz.LaneH.th_round | (apply KineticRiesz.LaneH.th_round <;> assumption) | (simp only [PalomarKR12.smooth_ext_iff, PalomarKR12.smooth_iff, PalomarKR12.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.th_round <;> assumption)
end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR12
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR12.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- SF-10 odd-N patch (internal helper node `th:round#oddN-patch`, not a numbered statement): the product
law satisfies, at every size, the all-N clauses of th:round other than eq:energy (eq:energy for i.i.d. data
is the shared node R-IID, owner B). Source precedent: th:failure's proof, l.6811. -/
theorem th_round_oddN_patch (d : ℕ) (f0 : Phase d → ℝ) (hf : IsProbDensity f0) :
    (∀ n : ℕ, marg 1 n (prodLaw f0 (1 + n)) = prodLaw f0 1) ∧
    (∀ k n : ℕ, klDiv (marg k n (prodLaw f0 (k + n))) (prodLaw f0 k) = 0) ∧
    (∀ N : ℕ, klDiv (prodLaw f0 N) (prodLaw f0 N) = 0) ∧
    (∀ D : Phase d → Phase d, Measurable D → ∀ N : ℕ, observedEntropy D (prodLaw f0 N) f0 = 0) ∧
    (∀ N : ℕ, IsSymmetric (prodLaw f0 N)) ∧
    (∀ N : ℕ, prodLaw f0 N = densLaw (prodDensity (N := N) f0)) ∧
    (ContDiff ℝ ∞ f0 → ∀ N : ℕ, ContDiff ℝ ∞ (prodDensity (N := N) f0)) :=
  by
    first | exact KineticRiesz.LaneH.th_round_oddN_patch | (apply KineticRiesz.LaneH.th_round_oddN_patch <;> assumption) | (simp only [PalomarKR12.smooth_ext_iff, PalomarKR12.smooth_iff, PalomarKR12.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.th_round_oddN_patch <;> assumption)
end PalomarKR12.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem weighted_iff {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ) (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsWeightedCharSol K w f₀ T f Φ ↔ KineticRiesz.IsWeightedCharSol K w f₀ T f Φ := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩; exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩; exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩

end PalomarKR12
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR12
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem tstar_eq {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    vlasovTStar K w f₀ = KineticRiesz.vlasovTStar K w f₀ := by
  simp only [vlasovTStar, KineticRiesz.vlasovTStar, PalomarKR12.weighted_iff]

end PalomarKR12
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR12
theorem cor_global {d : ℕ} (s : ℝ) (hs0 : 0 ≤ s) (c : ℝ) (hc : c ≠ 0)
    (hs : EqRange d s)
    (hcase : (d = 3 ∨ d = 4) ∨ (2 ≤ d ∧ s = 0) ∨
      (5 ≤ d ∧ 0 < s ∧ s ≤ 3 * ((d : ℝ) - 1) / ((d : ℝ) + 2) ∧ (c < 0 → s < 2)))
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀) :
    let K : Pos d → Pos d := fun x => c • rieszForce s x
    vlasovTStar K w f₀ = ⊤ ∧
    ∀ (T : ℝ), 0 < T →
      ∀ (Q : (N : ℕ) → Measure (Config d N)), (∀ N, IsProbabilityMeasure (Q N)) →
      ContiguousTo Q (prodLaw f₀) →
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
    first | exact KineticRiesz.cor_global | (apply KineticRiesz.cor_global <;> assumption) | (simp only [PalomarKR12.smooth_ext_iff, PalomarKR12.weighted_iff, PalomarKR12.smooth_iff, PalomarKR12.LaneH.unique_iff, PalomarKR12.tstar_eq] at *; apply KineticRiesz.cor_global <;> assumption)
end PalomarKR12
end
end
end
