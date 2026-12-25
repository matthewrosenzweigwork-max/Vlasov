module
public import KRStatements06
public import KineticRiesz.Frozen.LaneG.CorCov
public import KineticRiesz.Frozen.LaneG.ThContrast
public import KineticRiesz.Frozen.LaneB.LemStats

section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem riesz_iff {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (T : ℝ) (Φ : ℝ → Phase d → Phase d) :
    IsRieszCharSol s f₀ T Φ ↔ KineticRiesz.IsRieszCharSol s f₀ T Φ := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩

end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem smooth_ext_iff {d : ℕ} (s κ : ℝ) (G : ℝ → Pos d → Pos d) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSolExt s κ G f₀ a b f ↔ KineticRiesz.IsSmoothRieszSolExt s κ G f₀ a b f := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩; exact ⟨h0,h1,h2,h3,h4,h5⟩

end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem smooth_iff {d : ℕ} (s κ : ℝ) (f₀ : Phase d → ℝ) (a b : ℝ) (f : ℝ → Phase d → ℝ) :
    IsSmoothRieszSol s κ f₀ a b f ↔ KineticRiesz.IsSmoothRieszSol s κ f₀ a b f := by
  simp only [IsSmoothRieszSol, KineticRiesz.IsSmoothRieszSol, PalomarKR06.smooth_ext_iff]

end PalomarKR06
end
end
section
set_option autoImplicit false
public section
namespace PalomarKR06
open MeasureTheory Set
open scoped ENNReal NNReal
private theorem tmax_eq {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) :
    rieszTMax s f₀ = KineticRiesz.rieszTMax s f₀ := by
  simp only [rieszTMax, KineticRiesz.rieszTMax, PalomarKR06.riesz_iff]

end PalomarKR06
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- Candidate: cor:cov (l.506-508). Separate witnesses for the two refinements (R-G1). -/
theorem cor_cov (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s)
    (hyp : EqRange d s ∨ ∃ q : ℕ, 1 ≤ q ∧ q ≤ d / 2 ∧ 2 ≤ d - q ∧ orbitExp d s q < 1 / 4 ∧
      (4 ≤ d - q → Extra d s q)) :
    -- K0: the conclusions of th:contrast for g_s on [0,1]
    (∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qp Qm : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Qp N) ∧ IsSymmetric (densLaw (Qp N))) ∧
      (∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N))) ∧
      InitCond f₀ (fun N => densLaw (Qp N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qp N)) ∧
      InitCond f₀ (fun N => densLaw (Qm N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qm N)) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qp N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qp N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qm N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (mixLaw (densLaw (Qp N)) (densLaw (Qm N)))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        (∫ x, φ x * spatialDensity (f 1) x = 1) ∧
        ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 1 Φ ∧
          (∀ Φ', IsSmoothCharFlow s 1 f 0 1 Φ' → ∀ t ∈ Icc (0 : ℝ) 1, Φ' t = Φ t) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) 1, Config d k), Continuous Ψ ∧
            (∀ z (t : Icc (0 : ℝ) 1) i, Ψ z t i = Φ t (z i)) ∧
            (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                (densLaw (Qp (k + n)))) ∧
            ∀ F : C(Icc (0 : ℝ) 1, Config d k) →ᵇ ℝ,
              Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                  ∂(densLaw (Qp (k + n))))
                atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      Tendsto (fun n : ℕ => expectFirstAtOne s φ (densLaw (Qp (n + 1)))) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Qm (2 * n + 1 + 1))) ≤ 1 / 2 + ε) ∧
      InitCond f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      EnergyCond s f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 / 16 - ε ≤ covFirstTwoAtOne s φ
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2)))))) ∧
    -- K1: "In eq:range one can take Q_N^+ = f_0^{⊗N}"
    (EqRange d s → ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qm : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N))) ∧
      InitCond f₀ (prodLaw f₀) ∧ EnergyCond s f₀ (prodLaw f₀) ∧
      InitCond f₀ (fun N => densLaw (Qm N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qm N)) ∧
      (∀ N, ∀ᵐ Z ∂(prodLaw f₀ N), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (prodLaw f₀ N)) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qm N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (mixLaw (prodLaw f₀ N) (densLaw (Qm N)))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        (∫ x, φ x * spatialDensity (f 1) x = 1) ∧
        ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 1 Φ ∧
          (∀ Φ', IsSmoothCharFlow s 1 f 0 1 Φ' → ∀ t ∈ Icc (0 : ℝ) 1, Φ' t = Φ t) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) 1, Config d k), Continuous Ψ ∧
            (∀ z (t : Icc (0 : ℝ) 1) i, Ψ z t i = Φ t (z i)) ∧
            (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                (prodLaw f₀ (k + n))) ∧
            ∀ F : C(Icc (0 : ℝ) 1, Config d k) →ᵇ ℝ,
              Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                  ∂(prodLaw f₀ (k + n)))
                atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      Tendsto (fun n : ℕ => expectFirstAtOne s φ (prodLaw f₀ (n + 1))) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Qm (2 * n + 1 + 1))) ≤ 1 / 2 + ε) ∧
      InitCond f₀ (fun N => mixLaw (prodLaw f₀ N) (densLaw (Qm N))) ∧
      EnergyCond s f₀ (fun N => mixLaw (prodLaw f₀ N) (densLaw (Qm N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 / 16 - ε ≤ covFirstTwoAtOne s φ (mixLaw (prodLaw f₀ (2 * n + 2)) (densLaw (Qm (2 * n + 2)))))) ∧
    -- K2: "In the second case the convergence for Q_N^+ holds on every [0,T] with T < T_max"
    ((∃ q : ℕ, 1 ≤ q ∧ q ≤ d / 2 ∧ 2 ≤ d - q ∧ orbitExp d s q < 1 / 4 ∧
        (4 ≤ d - q → Extra d s q)) →
      ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qp Qm : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Qp N) ∧ IsSymmetric (densLaw (Qp N))) ∧
      (∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N))) ∧
      InitCond f₀ (fun N => densLaw (Qp N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qp N)) ∧
      InitCond f₀ (fun N => densLaw (Qm N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qm N)) ∧
      (∀ T : ℝ, 0 < T → ∀ N, ∀ᵐ Z ∂(densLaw (Qp N)), SurvivesUniquelyOn (odeField s 1) T Z) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qp N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qm N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (mixLaw (densLaw (Qp N)) (densLaw (Qm N)))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        (∫ x, φ x * spatialDensity (f 1) x = 1) ∧
        ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 1 Φ ∧
          (∀ Φ', IsSmoothCharFlow s 1 f 0 1 Φ' → ∀ t ∈ Icc (0 : ℝ) 1, Φ' t = Φ t) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) 1, Config d k), Continuous Ψ ∧
            (∀ z (t : Icc (0 : ℝ) 1) i, Ψ z t i = Φ t (z i)) ∧
            (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                (densLaw (Qp (k + n)))) ∧
            ∀ F : C(Icc (0 : ℝ) 1, Config d k) →ᵇ ℝ,
              Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) 1 Z))
                  ∂(densLaw (Qp (k + n))))
                atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f₀ →
        ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ ∧
          (∀ Φ', IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) T, Config d k), Continuous Ψ ∧
            (∀ z (t : Icc (0 : ℝ) T) i, Ψ z t i = Φ t (z i)) ∧
              (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) T Z))
                  (densLaw (Qp (k + n)))) ∧
            ∀ F : C(Icc (0 : ℝ) T, Config d k) →ᵇ ℝ,
              Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) T Z))
                  ∂(densLaw (Qp (k + n))))
                atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      Tendsto (fun n : ℕ => expectFirstAtOne s φ (densLaw (Qp (n + 1)))) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Qm (2 * n + 1 + 1))) ≤ 1 / 2 + ε) ∧
      InitCond f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      EnergyCond s f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 / 16 - ε ≤ covFirstTwoAtOne s φ
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2)))))) :=
  by
    first | exact KineticRiesz.LaneG.cor_cov | (apply KineticRiesz.LaneG.cor_cov <;> assumption) | (simp only [PalomarKR06.riesz_iff, PalomarKR06.smooth_ext_iff, PalomarKR06.smooth_iff, PalomarKR06.tmax_eq] at *; apply KineticRiesz.LaneG.cor_cov <;> assumption)
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
public section
noncomputable section
namespace PalomarKR06.LaneG
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
/-- Candidate: th:contrast (l.135-151). -/
theorem th_contrast (d : ℕ) (hd : d = 3 ∨ d = 4) :
    let s : ℝ := (d : ℝ) - 2
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qp Qm : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Qp N) ∧ IsSymmetric (densLaw (Qp N))) ∧
      (∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N))) ∧
      InitCond f₀ (fun N => densLaw (Qp N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qp N)) ∧
      InitCond f₀ (fun N => densLaw (Qm N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qm N)) ∧
      (∀ T : ℝ, 0 < T → ∀ N, ∀ᵐ Z ∂(densLaw (Qp N)), SurvivesUniquelyOn (odeField s 1) T Z) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qp N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qm N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (mixLaw (densLaw (Qp N)) (densLaw (Qm N)))) ∧
      -- (1)
      (∀ T : ℝ, 0 < T →
        ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 T f ∧
          (∀ f', IsSmoothRieszSol s 1 f₀ 0 T f' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t) ∧
          ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 T Φ ∧
            (∀ Φ', IsSmoothCharFlow s 1 f 0 T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) T, Config d k), Continuous Ψ ∧
              (∀ z (t : Icc (0 : ℝ) T) i, Ψ z t i = Φ t (z i)) ∧
              (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) T Z))
                  (densLaw (Qp (k + n)))) ∧
              ∀ F : C(Icc (0 : ℝ) T, Config d k) →ᵇ ℝ,
                Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) T Z))
                    ∂(densLaw (Qp (k + n))))
                  atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      -- (2)
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        ∫ x, φ x * spatialDensity (f 1) x = 1) ∧
      Tendsto (fun n : ℕ => expectFirstAtOne s φ (densLaw (Qp (n + 1)))) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Qm (2 * n + 1 + 1))) ≤ 1 / 2 + ε) ∧
      -- (3)
      InitCond f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      EnergyCond s f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 / 16 - ε ≤ covFirstTwoAtOne s φ
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2))))) :=
  by
    first | exact KineticRiesz.LaneG.th_contrast | (apply KineticRiesz.LaneG.th_contrast <;> assumption) | (simp only [PalomarKR06.riesz_iff, PalomarKR06.smooth_ext_iff, PalomarKR06.smooth_iff, PalomarKR06.tmax_eq] at *; apply KineticRiesz.LaneG.th_contrast <;> assumption)
end PalomarKR06.LaneG
end
end
end
section
set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace PalomarKR06
/-- lem:stats (l.772-788), stated for an arbitrary probability law `μ` on `𝔻` (R-B2: ruled
strengthening of the `f_t` setup of l.758-765; consumers instantiate `μ := densMeas (f t)`).
Clause (a) `‖𝒰(b)‖₂ ≤ 2‖b‖₂`; (b) eq:moment with `C_j` depending only on `j` (RULED scope);
(c) eq:tail with an absolute `C > 0` (RULED scope; `0 ≤ L` is TYPING, R-B3); (d) eq:triple with an
absolute `C > 0` uniform in `p ∈ [1,2]` (S3 literal). `d₂(b)` (l.766-769), the normalized sum over
ordered distinct triples, and "centered in each of three variables" are written out in place. -/
theorem lem_stats {d : ℕ} :
    (∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ] (b : Phase d → Phase d → ℝ),
      IsCentered μ μ b →
      eLpNorm (ustat (N := N) b) 2 (Measure.pi fun _ : Fin N => μ) ≤
        2 * eLpNorm (Function.uncurry b) 2 (μ.prod μ)) ∧
    (∀ j : ℕ, Even j → 2 ≤ j → ∃ C_j : ℝ, ∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (b : Phase d → Phase d → ℝ), IsCentered μ μ b →
      eLpNorm (ustat (N := N) b) j (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal C_j * (eLpNorm (Function.uncurry b) 2 (μ.prod μ) +
          ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) *
            max (essSup (fun z => eLpNorm (b z) 2 μ) μ)
              (essSup (fun z => eLpNorm (fun z' => b z' z) 2 μ) μ) +
          ENNReal.ofReal ((N : ℝ)⁻¹) * eLpNorm (Function.uncurry b) ∞ (μ.prod μ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (bN : ℕ → Phase d → Phase d → ℝ) (b : Phase d → Phase d → ℝ) (L q : ℝ),
      (∀ N, IsCentered μ μ (bN N)) →
      AEStronglyMeasurable (Function.uncurry b) (μ.prod μ) →
      Tendsto (fun N => eLpNorm (Function.uncurry (bN N) - Function.uncurry b) 2 (μ.prod μ))
        atTop (𝓝 0) →
      0 ≤ L → eLpNorm (Function.uncurry b) 2 (μ.prod μ) ≤ ENNReal.ofReal L → 1 ≤ q →
      limsup (fun N => ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) (bN N) Z| - C * L * q)
          ∂(Measure.pi fun _ : Fin N => μ)) atTop ≤ ENNReal.ofReal (C * L * Real.exp (-q))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (G : Phase d → Phase d → Phase d → ℝ) (p : ℝ),
      (Integrable (fun r : Phase d × Phase d × Phase d => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)) ∧
        (∀ᵐ q ∂(μ.prod μ), ∫ z, G z q.1 q.2 ∂μ = 0) ∧
        (∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 z q.2 ∂μ = 0) ∧
        ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 q.2 z ∂μ = 0) →
      1 ≤ p → p ≤ 2 →
      eLpNorm (fun Z : Config d N => (((N : ℝ) - 1) ^ 2)⁻¹ *
          ∑ r ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
            (fun r => r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2), G (Z r.1) (Z r.2.1) (Z r.2.2))
          (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (3 / p - 2)) *
          eLpNorm (fun r : Phase d × Phase d × Phase d => G r.1 r.2.1 r.2.2) (ENNReal.ofReal p)
            (μ.prod (μ.prod μ))) :=
  by
    first | exact KineticRiesz.lem_stats | (apply KineticRiesz.lem_stats <;> assumption) | (simp only [PalomarKR06.riesz_iff, PalomarKR06.smooth_ext_iff, PalomarKR06.smooth_iff, PalomarKR06.tmax_eq] at *; apply KineticRiesz.lem_stats <;> assumption)
end PalomarKR06
end
end
