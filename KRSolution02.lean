module
public import KRStatements02
public import KineticRiesz.Frozen.LaneH.PrGibbsRound
public import KineticRiesz.Frozen.LaneH.PrGibbsFailure
public import KineticRiesz.Frozen.LaneH.PrGibbsSlow
public import KineticRiesz.Frozen.LaneH.PrGibbsSlowPart1
public import KineticRiesz.Frozen.LaneG.ThFailure

section
set_option autoImplicit false
public section
namespace PalomarKR02
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem smooth_ext_iff {d : ℕ} (s κ : ℝ) (G : ℝ → Pos d → Pos d) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSolExt s κ G f₀ a b f ↔ KineticRiesz.IsSmoothRieszSolExt s κ G f₀ a b f := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩

end PalomarKR02
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem smooth_iff {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSol s κ f₀ a b f ↔ KineticRiesz.IsSmoothRieszSol s κ f₀ a b f := by
  simp only [IsSmoothRieszSol, KineticRiesz.IsSmoothRieszSol, PalomarKR02.smooth_ext_iff]

end PalomarKR02
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
private theorem unique_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsUniqueSmoothSol s f₀ a b f ↔ KineticRiesz.LaneH.IsUniqueSmoothSol s f₀ a b f := by
  simp only [IsUniqueSmoothSol, KineticRiesz.LaneH.IsUniqueSmoothSol, PalomarKR02.smooth_iff]

end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- pr:gibbs for the laws of th:round, with the observed-reference clause -/
theorem pr_gibbs_round (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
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
            observedEntropy (roundV Iplus ((N : ℝ) ^ (a - b))) (lawSeq Q N) f0 ≤ ENNReal.ofReal (ε * N)) ∧
          (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
          ∀ B : ℝ, ∀ Iplus : Finset (Fin d), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            ∀ β ∈ Set.Icc (0 : ℝ) B,
            observedGibbsEntropy s (roundX Iplus ((N : ℝ) ^ (-b))) (lawSeq Q N) f0 β ≤
              ENNReal.ofReal (ε * N) ∧
            observedGibbsEntropy s (roundV Iplus ((N : ℝ) ^ (a - b))) (lawSeq Q N) f0 β ≤
              ENNReal.ofReal (ε * N) :=
  by
    first | exact KineticRiesz.LaneH.pr_gibbs_round | (apply KineticRiesz.LaneH.pr_gibbs_round <;> assumption) | (simp only [PalomarKR02.smooth_ext_iff, PalomarKR02.smooth_iff, PalomarKR02.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.pr_gibbs_round <;> assumption)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- pr:gibbs (l.8313-8320) for the laws of th:failure (l.478-498): the constructed family satisfies every
th:failure clause and eq:gibbs for every `B`. Accepted statement b3ca331e (STATEMENT_DECISIONS 2026-12-16 19:08). -/
theorem pr_gibbs_failure (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    let m : ℕ := if 2 ≤ d then 2 else 3
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Q : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
      InitCond f₀ (fun N => densLaw (Q N)) ∧ EnergyCond s f₀ (fun N => densLaw (Q N)) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Q N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Q N))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        ∫ x, φ x * spatialDensity (f 1) x = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Q (m * (n + 1) - 1 + 1))) ≤ 1 / 2 + ε) ∧
      (∀ hd : 2 ≤ d, ∀ A : Pos d ≃ₗᵢ[ℝ] Pos d,
        A (EuclideanSpace.single (⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd) (Nat.zero_lt_succ 0)⟩ : Fin d) 1) =
            EuclideanSpace.single (⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd) (Nat.zero_lt_succ 0)⟩ : Fin d) 1 →
          ∀ x v, f₀ (A x, A v) = f₀ (x, v)) ∧
      (0 < s → Tendsto (fun n : ℕ =>
          InformationTheory.klDiv (densLaw (Q (m * n))) (prodLaw f₀ (m * n)) /
            ENNReal.ofReal (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)))
          atTop (𝓝 (ENNReal.ofReal (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1))))) ∧
      (s = 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * ((2 * n : ℕ) : ℝ) ^ 2) ≤
            InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ∧
          InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ≤
            ENNReal.ofReal (C * ((2 * n : ℕ) : ℝ) ^ 2))
      ∧ (∀ B : ℝ, EqGibbs s f₀ (fun N => densLaw (Q N)) B) :=
  by
    first | exact KineticRiesz.LaneH.pr_gibbs_failure | (apply KineticRiesz.LaneH.pr_gibbs_failure <;> assumption) | (simp only [PalomarKR02.smooth_ext_iff, PalomarKR02.smooth_iff, PalomarKR02.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.pr_gibbs_failure <;> assumption)
end PalomarKR02.LaneH
end
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- pr:gibbs for the laws of th:slow (headline) -/
theorem pr_gibbs_slow (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d) :
    ∃ f0 : Phase d → ℝ, ∃ f : ℝ → Phase d → ℝ, ∃ φ : Phase d → ℝ,
      ContDiff ℝ ∞ f0 ∧ IsProbDensity f0 ∧ IsUniqueSmoothSol s f0 0 1 f ∧
      ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
        ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, IsSmoothSymCompactLaw (Q N)) ∧
          InitEntropyCond f0 (lawSeq Q) ∧
          EnergyCond s f0 (lawSeq Q) ∧
          (∀ᶠ N : ℕ in atTop, klDiv (lawSeq Q N) (prodLaw f0 N) ≤ ENNReal.ofReal ((N : ℝ) * b N)) ∧
          (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z| :=
  by
    first | exact KineticRiesz.LaneH.pr_gibbs_slow | (apply KineticRiesz.LaneH.pr_gibbs_slow <;> assumption) | (simp only [PalomarKR02.smooth_ext_iff, PalomarKR02.smooth_iff, PalomarKR02.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.pr_gibbs_slow <;> assumption)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR02.LaneH
open MeasureTheory Filter Topology InformationTheory PalomarKR02
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
open scoped ENNReal NNReal ContDiff
open PalomarKR02.LaneG (densLaw IsCcProbDensity timeOne expectFirstAtOne)
/-- pr:gibbs for the laws of th:slow (1) -/
theorem pr_gibbs_slow_part1 (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) (hsd : s < d)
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
          (∀ B : ℝ, EqGibbs s f0 (lawSeq Q) B) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ h : 0 < N,
            δ ≤ |(∫ Z, φ (phaseAtOne s Z ⟨0, h⟩) ∂(lawSeq Q N)) - ∫ z, φ z * f 1 z| :=
  by
    first | exact KineticRiesz.LaneH.pr_gibbs_slow_part1 | (apply KineticRiesz.LaneH.pr_gibbs_slow_part1 <;> assumption) | (simp only [PalomarKR02.smooth_ext_iff, PalomarKR02.smooth_iff, PalomarKR02.LaneH.unique_iff] at *; apply KineticRiesz.LaneH.pr_gibbs_slow_part1 <;> assumption)
end PalomarKR02.LaneH
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR02.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- Candidate: th:failure (l.478-498). Joint witnesses (R-G2). v2.1: R-W3 conjuncts. -/
theorem th_failure (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    let m : ℕ := if 2 ≤ d then 2 else 3
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Q : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
      InitCond f₀ (fun N => densLaw (Q N)) ∧ EnergyCond s f₀ (fun N => densLaw (Q N)) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Q N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Q N))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        ∫ x, φ x * spatialDensity (f 1) x = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Q (m * (n + 1) - 1 + 1))) ≤ 1 / 2 + ε) ∧
      (∀ hd : 2 ≤ d, ∀ A : Pos d ≃ₗᵢ[ℝ] Pos d,
        A (EuclideanSpace.single (⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd) (Nat.zero_lt_succ 0)⟩ : Fin d) 1) =
            EuclideanSpace.single (⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd) (Nat.zero_lt_succ 0)⟩ : Fin d) 1 →
          ∀ x v, f₀ (A x, A v) = f₀ (x, v)) ∧
      (0 < s → Tendsto (fun n : ℕ =>
          InformationTheory.klDiv (densLaw (Q (m * n))) (prodLaw f₀ (m * n)) /
            ENNReal.ofReal (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)))
          atTop (𝓝 (ENNReal.ofReal (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1))))) ∧
      (s = 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * ((2 * n : ℕ) : ℝ) ^ 2) ≤
            InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ∧
          InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ≤
            ENNReal.ofReal (C * ((2 * n : ℕ) : ℝ) ^ 2)) :=
  by
    first | exact KineticRiesz.LaneG.th_failure | (apply KineticRiesz.LaneG.th_failure <;> assumption) | (simp only [PalomarKR02.smooth_ext_iff, PalomarKR02.smooth_iff, PalomarKR02.LaneH.unique_iff] at *; apply KineticRiesz.LaneG.th_failure <;> assumption)
end PalomarKR02.LaneG
end
end
end
