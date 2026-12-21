module
public import KineticRiesz.Pro.CovContracts
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Cov
open MeasureTheory Filter Topology Set KineticRiesz.LaneF KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.X5b KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneA.ThClassPathMeas KineticRiesz.Pro.ThMain
open scoped ENNReal NNReal BoundedContinuousFunction


private theorem iid_cov_dynamics {d : ℕ} {s : ℝ} {f₀ : Phase d → ℝ}
    (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hr : EqRange d s)
    (hf₀ : IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) :
    EnergyCond s f₀ (prodLaw f₀) ∧
      (∀ N, ∀ᵐ Z ∂(prodLaw f₀ N), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, IsSymmetric (prodLaw f₀ N)) := by
  have hs := eqRange_lt hr
  have hrng := lemRange_of hs0 (show s+1 < d by linarith)
  have hfcc : IsCcProbDensity f₀ := ⟨hf₀.2.1,hf₀.2.2,hf₀.1.1,hf₀.1.2.2⟩
  have ha (N : ℕ) := prodDens_facts hfcc N
  have hPe (N : ℕ) : densLaw (prodDens f₀ N) = prodLaw f₀ N := (ha N).2.2
  obtain ⟨h1,h3⟩ := iid_energy hd hs0 hs hf₀.1 hf₀.2.1.continuous hf₀.2.2
  exact ⟨⟨h1,fun N => (hPe N) ▸ (densLaw_dyn_facts hrng (prodDens f₀ N)).1,h3⟩,
    fun N => (hPe N) ▸ (densLaw_dyn_facts hrng (prodDens f₀ N)).2.1,
    fun N => (hPe N) ▸ (ha N).2.1⟩

private abbrev IIDCovPathTests {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0:ℝ) 1, Config d k), Continuous Ψ ∧
    (∀ z (t : Icc (0:ℝ) 1) i, Ψ z t i = Φ t (z i)) ∧
    (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) 1 Z))
        (prodLaw f₀ (k+n))) ∧
    ∀ F : C(Icc (0:ℝ) 1, Config d k) →ᵇ ℝ,
      Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) 1 Z)) ∂(prodLaw f₀ (k+n)))
        atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))

private theorem iid_cov_paths {d : ℕ} {s : ℝ} {f₀ : Phase d → ℝ} {φ : Pos d → ℝ}
    (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hr : EqRange d s)
    (hf₀ : IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀)
    (hφ : Continuous φ) (hbφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 1 f)
    (hint : (∫ x, φ x * spatialDensity (f 1) x) = 1) :
    (∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 1 Φ ∧
      (∀ Y, IsSmoothCharFlow s 1 f 0 1 Y → ∀ t ∈ Icc (0:ℝ) 1, Y t = Φ t) ∧ IIDCovPathTests s f₀ Φ) ∧
    Tendsto (fun n : ℕ => expectFirstAtOne s φ (prodLaw f₀ (n+1))) atTop (𝓝 1) := by
  have hs := eqRange_lt hr
  have hs1 : s+1 < d := by linarith
  have hrng := lemRange_of hs0 hs1
  obtain ⟨Φ,hΦ⟩ := exists_charFlow hrng one_pos hf
  obtain ⟨hu,hF⟩ := iid_labels hd hs0 hr hf₀.1 hf₀.2.1 hf₀.2.2 one_pos hf hΦ
  have hΦr := isRieszCharSol_of_smooth hs0 hs1 hf₀.1.1 hf₀.2.2 one_pos hf hΦ
  have hH : IIDCovPathTests s f₀ Φ := fixed_paths hs0 hΦr hF
  obtain ⟨Ψ,-,hΨ,-,hΨL⟩ := hH 1 le_rfl
  exact ⟨⟨Φ,hΦ,hu,hH⟩, positive_expect (Q := prodLaw f₀) hd hs0 hs hf₀.1 hf₀.2.2 hf hΦ hφ hbφ hint ⟨Ψ,hΨ,hΨL⟩⟩

/-- The exact EqRange refinement of cor:cov, with the provider for th:failure and frozen line 233. -/
theorem cor_cov_iid (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hr : EqRange d s) :
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qm : (N : ℕ) → Config d N → ℝ),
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
        1 / 16 - ε ≤ covFirstTwoAtOne s φ (mixLaw (prodLaw f₀ (2 * n + 2)) (densLaw (Qm (2 * n + 2))))) := by
  have hs := eqRange_lt hr
  have hrng := lemRange_of hs0 (show s+1 < d by linarith)
  obtain ⟨f₀,φ,Qm,hf₀,hφ,hQm,hIm,hEm,hSm,hMm,⟨f,hf,hfu,hint⟩,hgap,-⟩ := th_failure d s hrng
  have hgap' (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      expectFirstAtOne s φ (densLaw (Qm (2*n+1+1))) ≤ 1/2+ε := by
    filter_upwards [hgap ε he] with n hn
    let P : ℕ → Prop := fun M => expectFirstAtOne s φ (densLaw (Qm (M+1))) ≤ 1/2+ε
    change P (grpSize d * (n+1) - 1) at hn
    change P (2*n+1)
    have hPair : grpSize d = 2 := by simp [grpSize, hd]
    have J : grpSize d * (n+1) - 1 = 2*n+1 := by rw [hPair]; omega
    exact (congrArg P J).mp hn
  have hp (N : ℕ) : IsProbabilityMeasure (prodLaw f₀ N) :=
    KineticRiesz.Impl.LaneE.prodLaw_isProbabilityMeasure hf₀.1 N
  have hm (N : ℕ) : IsProbabilityMeasure (densLaw (Qm N)) :=
    densLaw_cc_prob (hQm N).1
  have hI := init_iid hf₀.1
  obtain ⟨hE,hS,hSym⟩ := iid_cov_dynamics hd hs0 hr hf₀
  have hM (N : ℕ) (ν : Measure (Config d N)) :
      AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) ν :=
    (ContinuousMap.measurable_iff_eval.1 (measurable_particlePathC_ode (d := d) (N := N) hs0 1)
      timeOne).aemeasurable
  obtain ⟨hPath,hL⟩ := iid_cov_paths hd hs0 hr hf₀ hφ.1.continuous hφ.2.2 hf hint
  have hMI := mix_init hf₀.1 hI hIm
  have hME := mix_energy hE hEm
  have hCov := covariance_even hSym (fun N => (hQm N).2) hs0 hφ.1.continuous hφ.2.2 hL hgap'
  exact ⟨f₀,φ,Qm,hf₀,hφ,hQm,hI,hE,hIm,hEm,hS,hSm,fun N => hM N _,hMm,fun N => hM N _,
    ⟨f,hf,hfu,hint,hPath⟩,hL,hgap',hMI,hME,hCov⟩

end KineticRiesz.Pro.Cov
