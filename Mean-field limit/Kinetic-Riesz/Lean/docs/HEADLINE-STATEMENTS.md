# The three headline statements in Lean

The blocks below are quoted verbatim from the source files. Each is followed in its file by ` :=` and the proof. `thm_main` lives in `namespace KineticRiesz` under `variable {d : ℕ}`; the other two live in `namespace KineticRiesz.LaneG`. All three files use `set_option autoImplicit false`.

**`thm:main`**, propagation of chaos before the existence time of the limit:

[View the declaration in the source](../KineticRiesz/Frozen/LaneC/ThmMain.lean). [Pinned original source](https://github.com/matthewrosenzweigwork-max/Vlasov/blob/57233eab43b29013a61c0868fc24ae1d958aa899/Mean-field%20limit/Kinetic-Riesz/KineticRiesz/Frozen/LaneC/ThmMain.lean#L61-L85).

```lean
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
              (prodLaw (f t) (k N)) ≤ ε)
```

**`th:contrast`**, the contrast theorem in dimensions 3 and 4:

[View the declaration in the source](../KineticRiesz/Frozen/LaneG/ThContrast.lean). [Pinned original source](https://github.com/matthewrosenzweigwork-max/Vlasov/blob/57233eab43b29013a61c0868fc24ae1d958aa899/Mean-field%20limit/Kinetic-Riesz/KineticRiesz/Frozen/LaneG/ThContrast.lean#L66-L106).

```lean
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
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2)))))
```

**`th:failure`**, failure of chaos for correlated initial data:

[View the declaration in the source](../KineticRiesz/Frozen/LaneG/ThFailure.lean). [Pinned original source](https://github.com/matthewrosenzweigwork-max/Vlasov/blob/57233eab43b29013a61c0868fc24ae1d958aa899/Mean-field%20limit/Kinetic-Riesz/KineticRiesz/Frozen/LaneG/ThFailure.lean#L61-L87).

```lean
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
            ENNReal.ofReal (C * ((2 * n : ℕ) : ℝ) ^ 2))
```
