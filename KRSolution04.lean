module
public import KRStatements04
public import KineticRiesz.Frozen.LaneH.PrGibbsSlowPart2
public import KineticRiesz.Frozen.LaneH.PrGibbsSlowBudget
public import KineticRiesz.Frozen.LaneH.PrGibbsSlowBudgetPart1
public import KineticRiesz.Frozen.LaneH.PrGibbsSlowBudgetPart2
public import KineticRiesz.Frozen.LaneH.ThSlow
public import KineticRiesz.Frozen.LaneH.ThSlowPart1
public import KineticRiesz.Frozen.LaneH.ThSlowPart2

section
set_option autoImplicit false
public section
namespace PalomarKR04
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem smooth_ext_iff {d : ℕ} (s κ : ℝ) (G : ℝ → Pos d → Pos d) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSolExt s κ G f₀ a b f ↔ KineticRiesz.IsSmoothRieszSolExt s κ G f₀ a b f := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩

end PalomarKR04
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR04
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem smooth_iff {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSol s κ f₀ a b f ↔ KineticRiesz.IsSmoothRieszSol s κ f₀ a b f := by
  simp only [IsSmoothRieszSol, KineticRiesz.IsSmoothRieszSol, PalomarKR04.smooth_ext_iff]

end PalomarKR04
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR04.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR04
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
private theorem unique_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsUniqueSmoothSol s f₀ a b f ↔ KineticRiesz.LaneH.IsUniqueSmoothSol s f₀ a b f := by
  simp only [IsUniqueSmoothSol, KineticRiesz.LaneH.IsUniqueSmoothSol, PalomarKR04.smooth_iff]

end PalomarKR04.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR04.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR04
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- pr:gibbs for the laws of th:slow (2), both alternatives -/
theorem pr_gibbs_slow_part2 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d)
    (hcase : ¬ (EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s))) :
    (∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
       ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
       ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
       ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
         ∃ Q : (N : ℕ) → Config d N → ℝ,
           (∀ N, Q N = prodDensity f0) ∧
           (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
           InitEntropyCond f0 (lawSeq Q) ∧
           EnergyCond s f0 (lawSeq Q) ∧
           (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
           (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
           ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
             δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|) ∨
    (∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
       ContDiff ℝ ∞ f0 ∧ (∃ F : SchwartzMap (Phase d) ℝ, ⇑F = f0) ∧ (∀ z, 0 < f0 z) ∧
       IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
       ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
       (∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ φ = fun z => ψ z.1) ∧
       ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
         ∃ Q : (N : ℕ) → Config d N → ℝ,
           (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
           InitEntropyCond f0 (lawSeq Q) ∧
           EnergyCond s f0 (lawSeq Q) ∧
           (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
           (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
           ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
             δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|) :=
  by
    first | exact KineticRiesz.LaneH.pr_gibbs_slow_part2 | (apply KineticRiesz.LaneH.pr_gibbs_slow_part2 <;> assumption) | (simp only [PalomarKR04.smooth_ext_iff, PalomarKR04.smooth_iff, PalomarKR04.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.pr_gibbs_slow_part2 <;> assumption)
end PalomarKR04.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR04.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR04
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- pr:gibbs first "In particular" for the laws of th:slow (headline) -/
theorem pr_gibbs_slow_budget (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      ∀ B : ℝ, ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitEntropyCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
            klDiv (lawSeq Q N) (gibbsRef s N f0 β) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z| :=
  by
    first | exact KineticRiesz.LaneH.pr_gibbs_slow_budget | (apply KineticRiesz.LaneH.pr_gibbs_slow_budget <;> assumption) | (simp only [PalomarKR04.smooth_ext_iff, PalomarKR04.smooth_iff, PalomarKR04.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.pr_gibbs_slow_budget <;> assumption)
end PalomarKR04.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR04.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR04
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- pr:gibbs first "In particular" for th:slow (1) -/
theorem pr_gibbs_slow_budget_part1 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d)
    (hcase : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)) :
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ φ = fun z => ψ z.1) ∧
      ∀ B : ℝ, ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
            klDiv (lawSeq Q N) (gibbsRef s N f0 β) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z| :=
  by
    first | exact KineticRiesz.LaneH.pr_gibbs_slow_budget_part1 | (apply KineticRiesz.LaneH.pr_gibbs_slow_budget_part1 <;> assumption) | (simp only [PalomarKR04.smooth_ext_iff, PalomarKR04.smooth_iff, PalomarKR04.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.pr_gibbs_slow_budget_part1 <;> assumption)
end PalomarKR04.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR04.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR04
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- pr:gibbs first "In particular" for th:slow (2) -/
theorem pr_gibbs_slow_budget_part2 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d)
    (hcase : ¬ (EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s))) :
    (∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
       ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
       ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
       ∀ B : ℝ, ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
         ∃ Q : (N : ℕ) → Config d N → ℝ,
           (∀ N, Q N = prodDensity f0) ∧
           (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
           InitEntropyCond f0 (lawSeq Q) ∧
           EnergyCond s f0 (lawSeq Q) ∧
           (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
             klDiv (lawSeq Q N) (gibbsRef s N f0 β) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
           ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
             δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|) ∨
    (∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
       ContDiff ℝ ∞ f0 ∧ (∃ F : SchwartzMap (Phase d) ℝ, ⇑F = f0) ∧ (∀ z, 0 < f0 z) ∧
       IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
       ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
       (∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ φ = fun z => ψ z.1) ∧
       ∀ B : ℝ, ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
         ∃ Q : (N : ℕ) → Config d N → ℝ,
           (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
           InitEntropyCond f0 (lawSeq Q) ∧
           EnergyCond s f0 (lawSeq Q) ∧
           (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ᶠ N : ℕ in atTop, ∀ β ∈ Set.Icc (0 : ℝ) B,
             klDiv (lawSeq Q N) (gibbsRef s N f0 β) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
           ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
             δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|) :=
  by
    first | exact KineticRiesz.LaneH.pr_gibbs_slow_budget_part2 | (apply KineticRiesz.LaneH.pr_gibbs_slow_budget_part2 <;> assumption) | (simp only [PalomarKR04.smooth_ext_iff, PalomarKR04.smooth_iff, PalomarKR04.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.pr_gibbs_slow_budget_part2 <;> assumption)
end PalomarKR04.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR04.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR04
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- th:slow headline (l.514-530) -/
theorem th_slow (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitEntropyCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z| :=
  by
    first | exact KineticRiesz.LaneH.th_slow | (apply KineticRiesz.LaneH.th_slow <;> assumption) | (simp only [PalomarKR04.smooth_ext_iff, PalomarKR04.smooth_iff, PalomarKR04.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.th_slow <;> assumption)
end PalomarKR04.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR04.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR04
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- th:slow (1) (l.532-534) -/
theorem th_slow_part1 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d)
    (hcase : EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s)) :
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ φ = fun z => ψ z.1) ∧
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z| :=
  by
    first | exact KineticRiesz.LaneH.th_slow_part1 | (apply KineticRiesz.LaneH.th_slow_part1 <;> assumption) | (simp only [PalomarKR04.smooth_ext_iff, PalomarKR04.smooth_iff, PalomarKR04.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.th_slow_part1 <;> assumption)
end PalomarKR04.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR04.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR04
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR04.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- th:slow (2) (l.535-540), both alternatives (R-H1) -/
theorem th_slow_part2 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d)
    (hcase : ¬ (EqRange d s ∨ (3 ≤ d ∧ EqLifeRange d s))) :
    (∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
       ContDiff ℝ ∞ f0 ∧ HasCompactSupport f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
       ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
       ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
         ∃ Q : (N : ℕ) → Config d N → ℝ,
           (∀ N, Q N = prodDensity f0) ∧
           (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
           InitEntropyCond f0 (lawSeq Q) ∧
           EnergyCond s f0 (lawSeq Q) ∧
           (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
           ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
             δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|) ∨
    (∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
       ContDiff ℝ ∞ f0 ∧ (∃ F : SchwartzMap (Phase d) ℝ, ⇑F = f0) ∧ (∀ z, 0 < f0 z) ∧
       IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
       ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
       (∃ ψ : Pos d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ φ = fun z => ψ z.1) ∧
       ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
         ∃ Q : (N : ℕ) → Config d N → ℝ,
           (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
           InitEntropyCond f0 (lawSeq Q) ∧
           EnergyCond s f0 (lawSeq Q) ∧
           (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
           (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
           ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
             δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z|) :=
  by
    first | exact KineticRiesz.LaneH.th_slow_part2 | (apply KineticRiesz.LaneH.th_slow_part2 <;> assumption) | (simp only [PalomarKR04.smooth_ext_iff, PalomarKR04.smooth_iff, PalomarKR04.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.th_slow_part2 <;> assumption)
end PalomarKR04.LaneH
end
end
