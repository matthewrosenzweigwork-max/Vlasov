module
public import KineticRiesz.LaneG.FailureAssemblyGen

/-! Diagonal restoration for the covariance consumer. The fixed-label entropy estimates,
not the unused extensive entropy asymptotics of th:failure, control InitCond. -/
set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.LaneF KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal
variable {d : ℕ}

theorem good_cov_slices {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) {lam a : ℝ} (ha : 0 < a)
    {φ₀ : Pos d → ℝ} (hφc : Continuous φ₀) (hφb : ∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1)
    {N : ℕ} (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) [IsProbabilityMeasure P₀]
    (hsym : IsSymmetric P₀) {g : Config d N → ℝ} (hgm : Measurable g) {C' : ℝ}
    (hgC : ∀ Z, g Z ∈ Icc 0 C')
    (hPeq : P₀ = (prodLaw fc N).withDensity fun Z => ENNReal.ofReal (g Z))
    {γ δ : ℝ} {K : ℕ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ)
    (hdom : (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc)
    (hEi : Integrable (fun Z : Config d N =>
      |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|)
      (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N))
    (hK : ∀ k ∈ Finset.Icc 1 K, ∀ hk : k ≤ N,
      InformationTheory.klDiv (margLE k hk P₀) (prodLaw fc k) ≤ ENNReal.ofReal γ)
    (hE1 : ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 - (kineticPart fc).toReal / 2|
        ∂P₀ ≤ ENNReal.ofReal γ)
    (hE2 : ∫⁻ Z, ENNReal.ofReal |((N : ℝ) ^ 2)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
            rieszPotential s ((Z p.1).1 - (Z p.2).1) -
          ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2| ∂P₀ ≤
        ENNReal.ofReal γ)
    (hsurv : ∀ᵐ Z ∂P₀, SurvivesUniquelyOn (odeField s lam) 1 Z)
    (hmeas : AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) P₀)
    (hT : ∫ Z, φ₀ ((particlePath (odeField s lam) 1 Z timeOne) ⟨0, h1⟩).1 ∂P₀ ≤ 1 / 2 + γ) :
    ∃ q : Config d N → ℝ, IsCcProbDensity q ∧ IsSymmetric (densLaw q) ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas (pushDens (phaseScale d ha.ne' ha.ne') fc)) ∧
      ∃ (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) (_ : IsProbabilityMeasure P₀),
        P₀ {Z | ¬ NoCollision Z} = 0 ∧
        (ENNReal.ofReal (1 - γ) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc ∧
        (∀ k (hk : k ≤ N), 1 ≤ k → k ≤ K →
          InformationTheory.klDiv (margLE k hk P₀) (prodLaw fc k) ≤ ENNReal.ofReal γ) ∧
        ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 - (kineticPart fc).toReal / 2|
          ∂P₀ ≤ ENNReal.ofReal γ ∧
        ∫⁻ Z, ENNReal.ofReal |((N : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
              rieszPotential s ((Z p.1).1 - (Z p.2).1) -
            ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2| ∂P₀ ≤
          ENNReal.ofReal γ ∧
        (∀ᵐ Z ∂P₀, SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
        AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) P₀ ∧
        ∫ Z, φ₀ ((particlePath (odeField s lam) 1 Z timeOne) ⟨0, h1⟩).1 ∂P₀ ≤ 1 / 2 + γ ∧
        IsProbabilityMeasure (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
          (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ) ∧
        ∫⁻ Z, ENNReal.ofReal
            |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|
            ∂(densLaw q) ≤
          ∫⁻ Z, ENNReal.ofReal
              |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|
            ∂(restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
              (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ) + ENNReal.ofReal δ ∧
        ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z) ∂(densLaw q) ≤
          ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z)
            ∂(restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
              (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ) + ENNReal.ofReal δ ∧
        (∀ k n (e : k + n = N),
          InformationTheory.klDiv (marg k n (e ▸ densLaw q))
              (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) ≤
            InformationTheory.klDiv (marg k n (e ▸ restoreQ h1
                (pushDens (phaseScale d ha.ne' ha.ne') fc)
                (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ))
              (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) + ENNReal.ofReal δ ∧
          InformationTheory.klDiv (marg k n (e ▸ restoreQ h1
                (pushDens (phaseScale d ha.ne' ha.ne') fc)
                (ENNReal.ofReal (1 - γ) • P₀.map (scaleMap a a)) γ))
              (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) ≤
            InformationTheory.klDiv (marg k n (e ▸ densLaw q))
              (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) + ENNReal.ofReal δ) := by
  have hs0 : 0 ≤ s := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h.le; exact h.ge]
  obtain ⟨q, hq, hqsym, hqmarg, hRp, hqE, hqT, hqK, -, -⟩ :=
    witness_for_N hs0 ha hfc h1 hsym hgm hgC hPeq hγ0 hγ1 hdom hEi hφc hφb hδ0
  have hcoll : P₀ {Z | ¬ NoCollision Z} = 0 := by
    rw [hPeq]
    exact withDensity_prodLaw_collision (one_le_d_of_hs hs) hfc.2.2.1 hfc.1.continuous.measurable _
  exact ⟨q, hq, hqsym, hqmarg, h1, P₀, inferInstance, hcoll, hdom,
    fun k hk hk1 hkK => hK k (Finset.mem_Icc.2 ⟨hk1, hkK⟩) hk, hE1, hE2, hsurv, hmeas,
    hT, hRp, hqE, hqT, hqK⟩



theorem failure_cov_assembly {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) {lam a : ℝ} (ha : 0 < a)
    (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1)
    {φ₀ : Pos d → ℝ} (hφc : Continuous φ₀) (hφb : ∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1)
    {m : ℕ} (hm : 0 < m) {P : ℕ → (n : ℕ) → Measure (Config d (m * n))}
    (hsym : ∀ j n, IsSymmetric (P j n))
    (hprob : ∀ j, ∀ᶠ n in atTop, IsProbabilityMeasure (P j n))
    (hS : ∀ j, ∀ᶠ n in atTop,
      ∃ g : Config d (m * n) → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ Z, g Z ∈ Icc 0 C) ∧
        P j n = (prodLaw fc (m * n)).withDensity fun Z => ENNReal.ofReal (g Z))
    (hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ h1 : 1 ≤ m * n,
      (ENNReal.ofReal (1 - ε) • P j n).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc)
    (hK : ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∀ hk : k ≤ m * n,
        InformationTheory.klDiv (margLE k hk (P j n)) (prodLaw fc k) ≤ ENNReal.ofReal ε)
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∫⁻ Z, ENNReal.ofReal |(2 * ((m * n : ℕ) : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 -
          (kineticPart fc).toReal / 2| ∂(P j n) ≤ ENNReal.ofReal ε ∧
      ∫⁻ Z, ENNReal.ofReal |(((m * n : ℕ) : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.univ : Finset (Fin (m * n) × Fin (m * n))).filter (fun p => p.1 < p.2),
              rieszPotential s ((Z p.1).1 - (Z p.2).1) -
            ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2|
          ∂(P j n) ≤ ENNReal.ofReal ε)
    (hT : ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ᵐ Z ∂(P j n), SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) (P j n) ∧
      ∀ i : Fin (m * n), ∫ Z, φ₀ ((particlePath (odeField s lam) 1 Z timeOne) i).1 ∂(P j n) ≤
        1 / 2 + ε) :
    ∃ Q : (N : ℕ) → Config d N → ℝ,
      (∀ N, IsCcProbDensity (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
      InitCond (pushDens (phaseScale d ha.ne' ha.ne') fc) (fun N => densLaw (Q N)) ∧
      EnergyCond s (pushDens (phaseScale d ha.ne' ha.ne') fc) (fun N => densLaw (Q N)) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Q N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne)
        (densLaw (Q N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s (fun x => φ₀ (a⁻¹ • x)) (densLaw (Q (m * (n + 1) - 1 + 1))) ≤
          1 / 2 + ε) := by
  have hs0 : 0 ≤ s := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h.le; exact h.ge]
  have hf₀ := isCcProbDensity_f₀ ha hfc
  -- energy integrability threshold
  obtain ⟨NE, hNE⟩ := eventually_atTop.1 (eventually_integrable_energy hs hf₀)
  -- every level
  have hall : ∀ k : ℕ, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      IsProbabilityMeasure (P j n) ∧
      (∃ g : Config d (m * n) → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ Z, g Z ∈ Icc 0 C) ∧
        P j n = (prodLaw fc (m * n)).withDensity fun Z => ENNReal.ofReal (g Z)) ∧
      (∀ h1 : 1 ≤ m * n,
        (ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) • P j n).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc) ∧
      (∀ k' ∈ Finset.Icc 1 k, ∀ hk : k' ≤ m * n,
        InformationTheory.klDiv (margLE k' hk (P j n)) (prodLaw fc k') ≤
          ENNReal.ofReal (1 / ((k : ℝ) + 2))) ∧
      (∫⁻ Z, ENNReal.ofReal |(2 * ((m * n : ℕ) : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 -
          (kineticPart fc).toReal / 2| ∂(P j n) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 2)) ∧
      ∫⁻ Z, ENNReal.ofReal |(((m * n : ℕ) : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.univ : Finset (Fin (m * n) × Fin (m * n))).filter (fun p => p.1 < p.2),
              rieszPotential s ((Z p.1).1 - (Z p.2).1) -
            ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2|
          ∂(P j n) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 2))) ∧
      ((∀ᵐ Z ∂(P j n), SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) (P j n) ∧
      ∀ i : Fin (m * n), ∫ Z, φ₀ ((particlePath (odeField s lam) 1 Z timeOne) i).1 ∂(P j n) ≤
        1 / 2 + 1 / ((k : ℝ) + 2)) := by
    intro k
    have he : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hKk : ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ k' ∈ Finset.Icc 1 k, ∀ hk : k' ≤ m * n,
        InformationTheory.klDiv (margLE k' hk (P j n)) (prodLaw fc k') ≤
          ENNReal.ofReal (1 / ((k : ℝ) + 2)) := by
      have h : ∀ k' ∈ Finset.Icc 1 k, ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ hk : k' ≤ m * n,
          InformationTheory.klDiv (margLE k' hk (P j n)) (prodLaw fc k') ≤
            ENNReal.ofReal (1 / ((k : ℝ) + 2)) :=
        fun k' hk' => hK k' (Finset.mem_Icc.1 hk').1 _ he
      filter_upwards [(Filter.eventually_all_finset _).2 h] with j hj
      exact (Filter.eventually_all_finset _).2 hj
    filter_upwards [Eventually.of_forall (f := atTop) hprob, Eventually.of_forall (f := atTop) hS,
      hD _ he, hKk, hE _ he, Eventually.of_forall (f := atTop) (hT _ he)]
      with j a1 a2 a3 a4 a5 a6
    filter_upwards [a1, a2, a3, a4, a5, a6] with n b1 b2 b3 b4 b5 b6
    exact ⟨b1, b2, b3, b4, b5, b6⟩
  -- diagonal
  obtain ⟨κ, jj, hκ, hA⟩ := exists_diag hall
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hA
  -- the witnesses
  have hQex : ∀ N, ∃ q : Config d N → ℝ, IsCcProbDensity q ∧ IsSymmetric (densLaw q) ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas (pushDens (phaseScale d ha.ne' ha.ne') fc)) ∧
      (¬ (m ∣ N ∧ max n₁ 1 ≤ N / m ∧ NE ≤ N) →
        densLaw q = prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ∧
      (m ∣ N ∧ max n₁ 1 ≤ N / m ∧ NE ≤ N →
      ∃ (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) (_ : IsProbabilityMeasure P₀),
        P₀ {Z | ¬ NoCollision Z} = 0 ∧
        (ENNReal.ofReal (1 - 1 / ((κ (N / m) : ℝ) + 2)) • P₀).map (fun Z => Z ⟨0, h1⟩) ≤
          densMeas fc ∧
        (∀ k (hk : k ≤ N), 1 ≤ k → k ≤ κ (N / m) →
          InformationTheory.klDiv (margLE k hk P₀) (prodLaw fc k) ≤
            ENNReal.ofReal (1 / ((κ (N / m) : ℝ) + 2))) ∧
        ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 - (kineticPart fc).toReal / 2|
          ∂P₀ ≤ ENNReal.ofReal (1 / ((κ (N / m) : ℝ) + 2)) ∧
        ∫⁻ Z, ENNReal.ofReal |((N : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
              rieszPotential s ((Z p.1).1 - (Z p.2).1) -
            ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2| ∂P₀ ≤
          ENNReal.ofReal (1 / ((κ (N / m) : ℝ) + 2)) ∧
        (∀ᵐ Z ∂P₀, SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
        AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) P₀ ∧
        ∫ Z, φ₀ ((particlePath (odeField s lam) 1 Z timeOne) ⟨0, h1⟩).1 ∂P₀ ≤
          1 / 2 + 1 / ((κ (N / m) : ℝ) + 2) ∧
        IsProbabilityMeasure (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
          (ENNReal.ofReal (1 - 1 / ((κ (N / m) : ℝ) + 2)) • P₀.map (scaleMap a a))
          (1 / ((κ (N / m) : ℝ) + 2))) ∧
        ∫⁻ Z, ENNReal.ofReal
            |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|
            ∂(densLaw q) ≤
          ∫⁻ Z, ENNReal.ofReal
              |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|
            ∂(restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
              (ENNReal.ofReal (1 - 1 / ((κ (N / m) : ℝ) + 2)) • P₀.map (scaleMap a a))
              (1 / ((κ (N / m) : ℝ) + 2))) + ENNReal.ofReal (1 / (((N / m : ℕ) : ℝ) + 1)) ∧
        ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z) ∂(densLaw q) ≤
          ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z)
            ∂(restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
              (ENNReal.ofReal (1 - 1 / ((κ (N / m) : ℝ) + 2)) • P₀.map (scaleMap a a))
              (1 / ((κ (N / m) : ℝ) + 2))) + ENNReal.ofReal (1 / (((N / m : ℕ) : ℝ) + 1)) ∧
        (∀ k n (e : k + n = N),
          InformationTheory.klDiv (marg k n (e ▸ densLaw q))
              (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) ≤
            InformationTheory.klDiv (marg k n (e ▸ restoreQ h1
                (pushDens (phaseScale d ha.ne' ha.ne') fc)
                (ENNReal.ofReal (1 - 1 / ((κ (N / m) : ℝ) + 2)) • P₀.map (scaleMap a a))
                (1 / ((κ (N / m) : ℝ) + 2))))
              (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) +
              ENNReal.ofReal (1 / (((N / m : ℕ) : ℝ) + 1)) ∧
          InformationTheory.klDiv (marg k n (e ▸ restoreQ h1
                (pushDens (phaseScale d ha.ne' ha.ne') fc)
                (ENNReal.ofReal (1 - 1 / ((κ (N / m) : ℝ) + 2)) • P₀.map (scaleMap a a))
                (1 / ((κ (N / m) : ℝ) + 2))))
              (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) ≤
            InformationTheory.klDiv (marg k n (e ▸ densLaw q))
              (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) +
              ENNReal.ofReal (1 / (((N / m : ℕ) : ℝ) + 1)))) := by
    intro N
    by_cases hg : m ∣ N ∧ max n₁ 1 ≤ N / m ∧ NE ≤ N
    · obtain ⟨⟨n, rfl⟩, hn0, hNEn⟩ := hg
      rw [Nat.mul_div_cancel_left n hm] at hn0 ⊢
      obtain ⟨hPp, ⟨g, hgm, ⟨C', hgC⟩, hPeq⟩, hdom, hKk, ⟨hE1, hE2⟩, hsurv,
        hmeas, hTT⟩ := hn₁ n (le_of_max_le_left hn0)
      have hn1 : 1 ≤ n := le_of_max_le_right hn0
      have h1 : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm.ne' (by omega))
      have hγ0 : (0 : ℝ) < 1 / ((κ n : ℝ) + 2) := by positivity
      have hγ1 : 1 / ((κ n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (κ n)]
      obtain ⟨q, hq, hqsym, hqmarg, hsl⟩ := good_cov_slices hs hfc ha hφc hφb h1 (P (jj n) n) (hsym _ _) hgm hgC hPeq (K := κ n) hγ0 hγ1
        (δ := 1 / ((n : ℝ) + 1)) (by positivity) (hdom h1) (hNE _ hNEn) hKk hE1 hE2
        hsurv hmeas (hTT ⟨0, h1⟩)
      exact ⟨q, hq, hqsym, hqmarg, fun hb => absurd ⟨dvd_mul_right m n, hn0, hNEn⟩ hb,
        fun _ => hsl⟩
    · obtain ⟨hcc, hsy, heq⟩ := prodDens_facts hf₀ N
      exact ⟨prodDens (pushDens (phaseScale d ha.ne' ha.ne') fc) N, hcc, hsy,
        fun i => by rw [heq]; exact prodLaw_map_eval (isProbDensity_of_isCcProbDensity hf₀) i,
        fun _ => heq, fun h => absurd h hg⟩
  choose Q hQ using hQex
  -- the levels
  have hdiv : Tendsto (fun N : ℕ => N / m) atTop atTop := Nat.tendsto_div_const_atTop hm.ne'
  have hγ : Tendsto (fun N : ℕ => 1 / ((κ (N / m) : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_level (hκ.comp hdiv)
  have hγ0 : ∀ N : ℕ, (0 : ℝ) < 1 / ((κ (N / m) : ℝ) + 2) := fun N => by positivity
  have hγ12 : ∀ N : ℕ, 1 / ((κ (N / m) : ℝ) + 2) ≤ 1 / 2 := fun N =>
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (κ (N / m))])
  have hγ1 : ∀ N : ℕ, 1 / ((κ (N / m) : ℝ) + 2) < 1 := fun N => (hγ12 N).trans_lt (by norm_num)
  have hδ : Tendsto (fun N : ℕ => 1 / (((N / m : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hdiv
  have hδ0 : ∀ N : ℕ, (0 : ℝ) ≤ 1 / (((N / m : ℕ) : ℝ) + 1) := fun N => by positivity
  have hδ1 : ∀ N : ℕ, 1 / (((N / m : ℕ) : ℝ) + 1) ≤ 1 := fun N => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (N / m)]
  have hev0 : ∀ᶠ n in atTop, m ∣ m * n ∧ max n₁ 1 ≤ m * n / m ∧ NE ≤ m * n := by
    filter_upwards [eventually_ge_atTop (max n₁ 1), eventually_ge_atTop NE] with n h h'
    exact ⟨dvd_mul_right m n, by rw [Nat.mul_div_cancel_left n hm]; exact h,
      h'.trans (Nat.le_mul_of_pos_left n hm)⟩
  have hev1 : ∀ᶠ n in atTop, m ∣ m * (n + 1) ∧ max n₁ 1 ≤ m * (n + 1) / m ∧ NE ≤ m * (n + 1) :=
    (tendsto_add_atTop_nat 1).eventually hev0
  have hbad : ∀ N, ¬ (m ∣ N ∧ max n₁ 1 ≤ N / m ∧ NE ≤ N) →
      (fun N => densLaw (Q N)) N = prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N :=
    fun N hb => (hQ N).2.2.2.1 hb
  refine ⟨Q, fun N => ⟨(hQ N).1, (hQ N).2.1⟩, ⟨fun n => marg_one_eq_prodLaw ((hQ (1 + n)).2.2.1 _),
    fun k hk => marg_limit hfc ha (μ := fun N => densLaw (Q N))
      (good := fun N => m ∣ N ∧ max n₁ 1 ≤ N / m ∧ NE ≤ N) (hκ.comp hdiv) hγ hγ0 hγ1 hδ hδ0
      hbad (fun N hg => ?_) k hk⟩,
    ⟨vlasovEnergyFinite_of_cc hs (isProbDensity_of_isCcProbDensity hf₀) hf₀.1.continuous hf₀.2.1,
      fun N => (densLaw_dyn_facts hs (Q N)).1,
      energy_limit hs hfc ha hrel (μ := fun N => densLaw (Q N))
      (good := fun N => m ∣ N ∧ max n₁ 1 ≤ N / m ∧ NE ≤ N) hγ hγ0 hγ1 hδ hδ0 hbad
        (fun N hg => ?_)⟩,
    fun N => (densLaw_dyn_facts hs (Q N)).2.1, fun N => (densLaw_dyn_facts hs (Q N)).2.2,
    c9_limit hs0 ha hrel hφc hφb (f₀ := pushDens (phaseScale d ha.ne' ha.ne') fc) hm (μ := fun N => densLaw (Q N))
      (good := fun N => m ∣ N ∧ max n₁ 1 ≤ N / m ∧ NE ≤ N) hγ hγ0 hγ1 hδ hδ0
      (fun N => (densLaw_dyn_facts hs (Q N)).1) hev1 (fun N hg => ?_)⟩
  · obtain ⟨h1, P₀, hP, -, s2, s3, -, -, -, -, -, -, -, -, s14⟩ := (hQ N).2.2.2.2 hg
    exact ⟨h1, P₀, hP, s2, s3, fun k n e => (s14 k n e).1⟩
  · obtain ⟨h1, P₀, hP, s1, s2, -, s6, s7, -, -, -, -, s12, -, -⟩ := (hQ N).2.2.2.2 hg
    exact ⟨h1, P₀, hP, s1, s2, s6, s7, s12⟩
  · obtain ⟨h1, P₀, hP, s1, -, -, -, -, s8, s9, s10, s11, -, s13, -⟩ :=
      (hQ N).2.2.2.2 hg
    exact ⟨h1, P₀, hP, s1, s8, s9, s10, s11, s13⟩


end KineticRiesz.Pro.CovPlane
