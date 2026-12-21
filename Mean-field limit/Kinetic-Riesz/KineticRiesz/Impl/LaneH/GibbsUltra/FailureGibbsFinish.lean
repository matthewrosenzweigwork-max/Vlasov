module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FailureFamilyKL
public import KineticRiesz.Impl.LaneH.GibbsUltra.SmallRangePartition
public import KineticRiesz.Impl.LaneH.GibbsUltra.SignedMeanModulation
public import KineticRiesz.Frozen.LaneG.ExpectFirstAtOne
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open KineticRiesz.LaneG KineticRiesz.LaneH MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

def FailurePaddedStmt (d : ℕ) (s : ℝ) : Prop :=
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
        A (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
            EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1 →
          ∀ x v, f₀ (A x, A v) = f₀ (x, v)) ∧
      (0 < s → Tendsto (fun n : ℕ =>
          InformationTheory.klDiv (densLaw (Q (m * n))) (prodLaw f₀ (m * n)) /
            ENNReal.ofReal (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)))
          atTop (𝓝 (ENNReal.ofReal (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1))))) ∧
      (s = 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * ((2 * n : ℕ) : ℝ) ^ 2) ≤
            InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ∧
          InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ≤
            ENNReal.ofReal (C * ((2 * n : ℕ) : ℝ) ^ 2)) ∧
      (∀ N, ¬m ∣ N → densLaw (Q N) = prodLaw f₀ N)

def GibbsFailureStmt (d : ℕ) (s : ℝ) : Prop :=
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
        A (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
            EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1 →
          ∀ x v, f₀ (A x, A v) = f₀ (x, v)) ∧
      (0 < s → Tendsto (fun n : ℕ =>
          InformationTheory.klDiv (densLaw (Q (m * n))) (prodLaw f₀ (m * n)) /
            ENNReal.ofReal (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)))
          atTop (𝓝 (ENNReal.ofReal (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1))))) ∧
      (s = 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * ((2 * n : ℕ) : ℝ) ^ 2) ≤
            InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ∧
          InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ≤
            ENNReal.ofReal (C * ((2 * n : ℕ) : ℝ) ^ 2)) ∧
      (∀ B : ℝ, EqGibbs s f₀ (fun N => densLaw (Q N)) B)

/-- The Gibbs extension of the precise same constructor, with its product padding evidence. -/
theorem failureGibbsFinish (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (hSource : FailurePaddedStmt d s) : GibbsFailureStmt d s := by
  unfold FailurePaddedStmt at hSource
  unfold GibbsFailureStmt
  intro m
  obtain ⟨f₀,φ,Q,hf,hφ,hQ,hInit,hEnergy,hSurv,hMeas,hCont,hGap,hInv,hCost,hLog,hPad⟩ := hSource
  have hm : 0 < m := by dsimp [m]; split <;> norm_num
  have hS : 0 < s ∨ (s = 0 ∧ m = 2) := by
    rcases hs with h | h
    · exact Or.inl h.1
    · exact Or.inr ⟨h.1,by dsimp [m]; rw [ite_eq_left h.2]⟩
  have hKL := failureFamily_kl_finite hm hS hf.1 (fun N => densLaw (Q N)) hPad hCost hLog
  have hPr (N : ℕ) : IsProbabilityMeasure (densLaw (Q N)) := by
    have hq := (hQ N).1
    have hi : Integrable (Q N) := by
      by_contra h
      have hOne := hq.2.2.2
      rw [integral_undef h] at hOne
      exact zero_ne_one hOne
    constructor
    rw [densLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hq.2.2.1), hq.2.2.2,ENNReal.ofReal_one]
  let : ∀ N, IsProbabilityMeasure (densLaw (Q N)) := hPr
  refine ⟨f₀,φ,Q,hf,hφ,hQ,hInit,hEnergy,hSurv,hMeas,hCont,hGap,hInv,hCost,hLog,fun B => ?_⟩
  have hZ : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ β ∈ Icc (0 : ℝ) B,
      partitionFn s N f₀ β ≠ 0 ∧ partitionFn s N f₀ β ≠ ⊤ ∧
      (1 / (N : ℝ)) * |Real.log (partitionFn s N f₀ β).toReal| ≤ ε := by
    rcases hs with h | h
    · obtain ⟨M,hM⟩ := spatialDensity_bounded hf.2.1.continuous hf.2.2
      have hW := modEnergyWellDefined_of_bounded h.1 h.2 hf.1 hf.2.1.continuous.measurable hM
      exact log_partitionFn_div_tendsto h.1 h.2 hf.1 hf.2.1.continuous.measurable hM hW B
    · rw [h.1]
      exact compact_smallRange_logZ le_rfl
        (by
          have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
          linarith)
        hf.1 hf.2.1 hf.2.2 (Or.inr ⟨rfl,h.2⟩)
  exact eqGibbs_of_compact_exactMargs hs hf.1 hf.2.1 hf.2.2
    (fun N => densLaw (Q N)) (fun N => (hQ N).2) hInit hEnergy hKL B hZ

end KineticRiesz.Impl.LaneH.GibbsUltra
