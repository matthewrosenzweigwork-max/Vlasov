module
public import KRStatements14
public import KineticRiesz.Frozen.LaneC.CorContig
public import KineticRiesz.Frozen.LaneA.CorWeak
public import KineticRiesz.Frozen.LaneA.CorWeakL2
public import KineticRiesz.Frozen.LaneA.CorWeakConclusions

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PalomarKR14
private theorem weighted_iff {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) (T : ℝ)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsWeightedCharSol K w f₀ T f Φ ↔ KineticRiesz.IsWeightedCharSol K w f₀ T f Φ := by
  constructor
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
  · rintro ⟨ha,hb,hc,hd,he,hf,hg,hh⟩; exact ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
private theorem tstar_eq {d : ℕ} (K : Pos d → Pos d) (w f₀ : Phase d → ℝ) :
    vlasovTStar K w f₀ = KineticRiesz.vlasovTStar K w f₀ := by
  simp only [vlasovTStar, KineticRiesz.vlasovTStar, weighted_iff]
end PalomarKR14
end
end


section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
variable {d : ℕ}
open PalomarKR14.LaneC.Contig (IsChaoticM modGibbs)
theorem cor_contig (s : ℝ) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) / 2)
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hρ : ∃ Mρ : ℝ≥0∞, Mρ < ∞ ∧ ∀ᵐ x : Pos d, spatialDensityL f₀ x ≤ Mρ)
    (hlog : s = 0 → ∃ R : ℝ, ∀ᵐ x : Pos d, R < ‖x‖ → spatialDensityL f₀ x = 0)
    (β : ℕ → ℝ) (B : ℝ) (hβ : ∀ N, 0 ≤ β N ∧ β N ≤ B) :
    (ContiguousTo (fun N => modGibbs s f₀ N (β N)) (prodLaw f₀) ∧
      ContiguousTo (prodLaw f₀) (fun N => modGibbs s f₀ N (β N))) ∧
    ∀ t : ℝ, ∀ ht : 0 ≤ t,
      (∀ N : ℕ,
        AEMeasurable (fun Z => particlePath (odeField s 1) t Z ⟨t, ht, le_rfl⟩) (prodLaw f₀ N) ∧
        AEMeasurable (fun Z => particlePath (odeField s 1) t Z ⟨t, ht, le_rfl⟩)
          (modGibbs s f₀ N (β N))) ∧
      ∀ μ : Measure (Phase d), IsProbabilityMeasure μ →
      (IsChaoticM (fun N => lawAt (odeField s 1) t (prodLaw f₀ N) ⟨t, ht, le_rfl⟩) μ ↔
       IsChaoticM (fun N => lawAt (odeField s 1) t (modGibbs s f₀ N (β N)) ⟨t, ht, le_rfl⟩) μ) :=
  by
    first | exact KineticRiesz.cor_contig | (apply KineticRiesz.cor_contig <;> assumption) | (simp only [PalomarKR14.weighted_iff, PalomarKR14.tstar_eq] at *; apply KineticRiesz.cor_contig <;> assumption)
end PalomarKR14
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
theorem cor_weak {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (K : Pos d → Pos d) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d)
    (hg : IsDistribSolution f₀ T g G) (hG : IsForceOf K T g G)
    (hρ : (3 ≤ d ∧ ∃ p : ℝ, (1 < p ∧ p ≤ 2 ∧ 2 * (d : ℝ) / (2 * d - s - 2) < p ∧
        ((d : ℝ) - 1) / (d - 1 - s) ≤ p) ∧ SpatialL2Lp T g p) ∨
      (d = 2 ∧ ForceL1W1Inf T G)) :
    ∃ _hT : (T : ℝ≥0∞) < vlasovTStar K w f₀,
      ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
        (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d),
          IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (g t : Measure (Phase d)) = volume.withDensity (fun z => ENNReal.ofReal (f t z)) :=
  by
    first | exact KineticRiesz.cor_weak | (apply KineticRiesz.cor_weak <;> assumption) | (simp only [PalomarKR14.weighted_iff, PalomarKR14.tstar_eq] at *; apply KineticRiesz.cor_weak <;> assumption)
end PalomarKR14
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
theorem cor_weak_L2 {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hs : EqRange d s)
    (K : Pos d → Pos d) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hlen : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d)
    (hg : IsDistribSolution f₀ T g G) (hG : IsForceOf K T g G)
    (hρ : (3 ≤ d ∧ SpatialL2Lp T g 2) ∨ (d = 2 ∧ ForceL1W1Inf T G)) :
    ∃ _hT : (T : ℝ≥0∞) < vlasovTStar K w f₀,
      ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
        (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d),
          IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (g t : Measure (Phase d)) = volume.withDensity (fun z => ENNReal.ofReal (f t z)) :=
  by
    first | exact KineticRiesz.cor_weak_L2 | (apply KineticRiesz.cor_weak_L2 <;> assumption) | (simp only [PalomarKR14.weighted_iff, PalomarKR14.tstar_eq] at *; apply KineticRiesz.cor_weak_L2 <;> assumption)
end PalomarKR14
end
end
end
section
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR14
theorem cor_weak_conclusions : CorWeakConclusionsStatement :=
  by
    unfold CorWeakConclusionsStatement
    first | exact KineticRiesz.cor_weak_conclusions | (intro d hd s hs0 hs K hKreg CK hK w f₀ hw hlen T g G hg hG hρ; simp only [PalomarKR14.weighted_iff, PalomarKR14.tstar_eq] at *; apply KineticRiesz.cor_weak_conclusions <;> assumption)
end PalomarKR14
end
end
end
