module
public import KineticRiesz.LaneG.FailureAssemblyGen
public import KineticRiesz.LaneG.RoundObsScale
public import KineticRiesz.LaneG.RoundObsWitness
public import KineticRiesz.Frozen.LaneH.ThRoundOddNPatch

/-! Rounded analogue of FailureAssemblyGen (manuscript lines 7272–7278).
We carry a finite family of observations, including the identity, through
the same diagonal. The envelope is a nonnegative per-particle upper bound. -/
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.LaneF KineticRiesz.LaneH KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Round
open scoped ENNReal NNReal
variable {d L : ℕ}

theorem entropy_cost {γ δ R : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hγ : 0 < γ) (hγ' : γ < 1) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    {X Y : ℝ≥0∞} (hx : X ≤ ENNReal.ofReal ((R + γ) * N))
    (hy : Y ≤ ENNReal.ofReal (1 - γ) * X +
          ENNReal.ofReal (N * γ * Real.log (1 / γ)) + ENNReal.ofReal δ) :
    Y ≤ ENNReal.ofReal ((R + (γ + γ * Real.log (1 / γ) + δ)) * N) := by
  have hl := mul_log_one_div_nonneg hγ hγ'.le
  have hm : ENNReal.ofReal (1 - γ) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (by linarith)
  have hv : ENNReal.ofReal (1 - γ) * X ≤ ENNReal.ofReal ((R + γ) * N) :=
    (mul_le_of_le_one_left (bot_le : (0 : ℝ≥0∞) ≤ X) hm).trans hx
  refine hy.trans ((add_le_add (add_le_add hv (le_refl _)) (le_refl _)).trans ?_)
  have hnn : 0 ≤ (N : ℝ) * γ * Real.log (1 / γ) := by
    rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hl
  rw [← ENNReal.ofReal_add (by positivity) hnn, ← ENNReal.ofReal_add (by positivity) hδ]
  apply ENNReal.ofReal_le_ofReal
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [mul_nonneg hδ (sub_nonneg.mpr h1)]

theorem round_slices {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) {lam a : ℝ} (ha : 0 < a)
    {φ₀ : Pos d → ℝ} (hφc : Continuous φ₀) (hφb : ∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1)
    (D : Fin L → Phase d → Phase d) (hDm : ∀ i, Measurable (D i))
    (R : Fin L → ℝ) (hR : ∀ i, 0 ≤ R i) {N : ℕ} (h1 : 1 ≤ N) (P₀ : Measure (Config d N)) [IsProbabilityMeasure P₀]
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
    (hO : ∀ i, observedEntropy (D i) (P₀.map (scaleMap a a))
          (pushDens (phaseScale d ha.ne' ha.ne') fc) ≤ ENNReal.ofReal ((R i + γ) * N))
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
              (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) + ENNReal.ofReal δ) ∧
        ∀ i, observedEntropy (D i) (densLaw q) (pushDens (phaseScale d ha.ne' ha.ne') fc) ≤
          ENNReal.ofReal ((R i + (γ + γ * Real.log (1 / γ) + δ)) * N) := by
  have hs0 : 0 ≤ s := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact h.le; exact h.ge]
  obtain ⟨q, hq, hqsym, hqmarg, hRp, hqE, hqT, hqK, -, -, hqO⟩ :=
    witness_for_N_obs hs0 ha hfc h1 hsym hgm hgC hPeq hγ0 hγ1 hdom hEi hφc hφb D hDm hδ0
  have hcoll : P₀ {Z | ¬ NoCollision Z} = 0 := by
    rw [hPeq]
    exact withDensity_prodLaw_collision (one_le_d_of_hs hs) hfc.2.2.1 hfc.1.continuous.measurable _
  exact ⟨q, hq, hqsym, hqmarg, h1, P₀, inferInstance, hcoll, hdom,
    fun k hk hk1 hkK => hK k (Finset.mem_Icc.2 ⟨hk1, hkK⟩) hk, hE1, hE2, hsurv, hmeas,
    hT, hRp, hqE, hqT, hqK, fun i => entropy_cost h1 hγ0 hγ1 hδ0.le (hR i) (hO i) (hqO i)⟩

end KineticRiesz.Pro.Round
