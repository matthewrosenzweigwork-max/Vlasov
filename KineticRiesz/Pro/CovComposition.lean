module
public import KineticRiesz.Pro.CovAxis

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Cov
open MeasureTheory Filter Topology Set KineticRiesz.LaneF KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.X5a KineticRiesz.Impl.LaneE.X5b KineticRiesz.Impl.LaneA.LemEst
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal BoundedContinuousFunction

def UnitCov (d : ℕ) (s : ℝ) : Prop :=
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qp Qm : (N : ℕ) → Config d N → ℝ),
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
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2)))))

def ProductCov (d : ℕ) (s : ℝ) : Prop :=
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
        1 / 16 - ε ≤ covFirstTwoAtOne s φ (mixLaw (prodLaw f₀ (2 * n + 2)) (densLaw (Qm (2 * n + 2)))))

def HorizonCov (d : ℕ) (s : ℝ) : Prop :=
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
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2)))))

theorem axial_cov (d q : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s)
    (hq : 2*q < d) (hp : 2 ≤ d-q)
    (horb : orbitExp d s q < 1/4) (hextra : 4 ≤ d-q → Extra d s q) :
    HorizonCov d s := by
  have hs := orbit_lt hp horb
  have hs1 : s+1 < d := by linarith
  have hfail := th_failure d s (lemRange_of hs0 hs1)
  obtain ⟨f₀,φ,Qm,hf₀,hφ,hQm,hi,he,hS,-,hF,hG,hRot,-⟩ := hfail
  obtain ⟨ho,hex⟩ := strict_orbit_to_F d q s (by omega) horb hextra
  refine cov_of_rotation_failure d q hd s hs0 hs hq.le hp ho hex f₀ φ Qm hf₀
    (fun α z => hRot hd (rotLIE q hq.le α) (rot_last_fixed hd hq.le hq α) z.1 z.2)
    hφ hQm hi he hS hF (fun ε hε => ?_)
  filter_upwards [hG ε hε] with n hn
  let P : ℕ → Prop := fun M => expectFirstAtOne s φ (densLaw (Qm (M+1))) ≤ 1/2+ε
  change P (grpSize d * (n+1) - 1) at hn
  change P (2*n+1)
  have hPair : grpSize d = 2 := by simp [grpSize, hd]
  have J : grpSize d * (n+1) - 1 = 2*n+1 := by rw [hPair]; omega
  exact (congrArg P J).mp hn

theorem unit_of_horizon {d : ℕ} {s : ℝ} (h : HorizonCov d s) :
    UnitCov d s := by
  obtain ⟨f,φ,P,Q,hf,hφ,hP,hQ,hiP,heP,hiQ,heQ,hS,hSQ,hmP,hmQ,hmPQ,hL,-,h1,h2,hI,hE,hC⟩ := h
  exact ⟨f,φ,P,Q,hf,hφ,hP,hQ,hiP,heP,hiQ,heQ,hS 1 one_pos,hSQ,hmP,hmQ,hmPQ,hL,h1,h2,hI,hE,hC⟩

theorem unit_of_product {d : ℕ} {s : ℝ} (h : ProductCov d s) :
    UnitCov d s := by
  obtain ⟨f,φ,Q,hf,hφ,hQ,hiP,heP,hiQ,heQ,hS,hSQ,hmP,hmQ,hmPQ,hL,h1,h2,hI,hE,hC⟩ := h
  let P := prodDens f
  have hpcc : IsCcProbDensity f := ⟨hf.2.1,hf.2.2,hf.1.1,hf.1.2.2⟩
  have hP (N : ℕ) := prodDens_facts hpcc N
  have heq (N : ℕ) : densLaw (P N) = prodLaw f N := (hP N).2.2
  refine ⟨f,φ,P,Q,hf,hφ,fun N => ⟨(hP N).1,(hP N).2.1⟩,hQ,?_,?_,hiQ,heQ,?_,hSQ,?_,hmQ,?_,
    ?_,?_,h2,?_,?_,?_⟩
  · simpa only [heq] using hiP
  · simpa only [heq] using heP
  · simpa only [heq] using hS
  · simpa only [heq] using hmP
  · simpa only [heq] using hmPQ
  · simpa only [heq] using hL
  · simpa only [heq] using h1
  · simpa only [heq] using hI
  · simpa only [heq] using hE
  · simpa only [heq] using hC

theorem horizon_of_reselect (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hr : EqRange d s)
    (hyp : ∃ q : ℕ, 1 ≤ q ∧ q ≤ d/2 ∧ 2 ≤ d-q ∧ orbitExp d s q < 1/4 ∧
      (4 ≤ d-q → Extra d s q)) : HorizonCov d s := by
  obtain ⟨q, -, hq, hp, horb, hextra⟩ := axis_choice d s hr hyp
  exact axial_cov d q hd s hs0 hq hp horb hextra

end KineticRiesz.Pro.Cov
