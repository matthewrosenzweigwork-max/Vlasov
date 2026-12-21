module
public import KineticRiesz.Ext.KRFinal.Slice
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillRoundWitness
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillRoundPotential
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.LaneF KineticRiesz.LaneH KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Round
  KineticRiesz.Pro.Round
open scoped ENNReal NNReal
variable {d L : ℕ}

/-- The original round slice, with the actual finite domination cap and
the filled interaction cost on the very same selected smooth law. -/
theorem round_slices_filled {s : ℝ} (hs : 0 < s) (hsd : s < d)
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
    (hW : ModEnergyWellDefined s (pushDens (phaseScale d ha.ne' ha.ne') fc))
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
      ∃ (h1 : 1 ≤ N) (P' : Measure (Config d N)) (_ : IsProbabilityMeasure P'),
        P' {Z | ¬ NoCollision Z} = 0 ∧
        (ENNReal.ofReal (1 - γ) • P').map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc ∧
        (∀ k (hk : k ≤ N), 1 ≤ k → k ≤ K →
          InformationTheory.klDiv (margLE k hk P') (prodLaw fc k) ≤ ENNReal.ofReal γ) ∧
        ∫⁻ Z, ENNReal.ofReal |(2 * (N : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 - (kineticPart fc).toReal / 2|
          ∂P' ≤ ENNReal.ofReal γ ∧
        ∫⁻ Z, ENNReal.ofReal |((N : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
              rieszPotential s ((Z p.1).1 - (Z p.2).1) -
            ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2| ∂P' ≤
          ENNReal.ofReal γ ∧
        (∀ᵐ Z ∂P', SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
        AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) P' ∧
        ∫ Z, φ₀ ((particlePath (odeField s lam) 1 Z timeOne) ⟨0, h1⟩).1 ∂P' ≤ 1 / 2 + γ ∧
        IsProbabilityMeasure (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
          (ENNReal.ofReal (1 - γ) • P'.map (scaleMap a a)) γ) ∧
        ∫⁻ Z, ENNReal.ofReal
            |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|
            ∂(densLaw q) ≤
          ∫⁻ Z, ENNReal.ofReal
              |particleEnergy s Z - vlasovEnergy s (pushDens (phaseScale d ha.ne' ha.ne') fc)|
            ∂(restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
              (ENNReal.ofReal (1 - γ) • P'.map (scaleMap a a)) γ) + ENNReal.ofReal δ ∧
        ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z) ∂(densLaw q) ≤
          ∫⁻ Z, ENNReal.ofReal (c9Test s (fun x => φ₀ (a⁻¹ • x)) ⟨0, h1⟩ Z)
            ∂(restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
              (ENNReal.ofReal (1 - γ) • P'.map (scaleMap a a)) γ) + ENNReal.ofReal δ ∧
        (∀ k n (e : k + n = N),
          InformationTheory.klDiv (marg k n (e ▸ densLaw q))
              (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) ≤
            InformationTheory.klDiv (marg k n (e ▸ restoreQ h1
                (pushDens (phaseScale d ha.ne' ha.ne') fc)
                (ENNReal.ofReal (1 - γ) • P'.map (scaleMap a a)) γ))
              (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) k) + ENNReal.ofReal δ) ∧
        (∀ i, observedEntropy (D i) (densLaw q) (pushDens (phaseScale d ha.ne' ha.ne') fc) ≤
          ENNReal.ofReal ((R i + (γ + γ * Real.log (1 / γ) + δ)) * N)) ∧
        (∃ c : ℝ≥0∞, c ≠ ∞ ∧ densLaw q ≤ c • prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ∧
        (∀ i,
          (∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw
            (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) (fun Z k => D i (Z k)) (densLaw q)) ≤
          (∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw
            (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) (fun Z k => D i (Z k))
            (restoreQ h1 (pushDens (phaseScale d ha.ne' ha.ne') fc)
              (ENNReal.ofReal (1 - γ) • P'.map (scaleMap a a)) γ)) + ENNReal.ofReal δ) ∧ P' = P₀ := by
  let f := pushDens (phaseScale d ha.ne' ha.ne') fc
  have hf := isProbDensity_of_isCcProbDensity (isCcProbDensity_f₀ ha hfc)
  have hPInt := particlePotential_integrable_prodLaw hf hs hW N
  have hVi : (∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂prodLaw f N) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hPInt (ae_of_all _ (particlePotential_nonneg hs))]
    exact ENNReal.ofReal_ne_top
  obtain ⟨q,hq,hqsym,hqmarg,hCq,hRp,hqE,hqT,hqK,hqO,hPot⟩ :=
    witness_for_N_observed_filled hs.le ha hfc h1 P₀ hsym hgm hgC hPeq hγ0 hγ1 hδ0 hdom hφc hφb
      D hDm ((measurable_particlePotential s).ennreal_ofReal) hVi hEi
  have hcoll : P₀ {Z | ¬ NoCollision Z} = 0 := by
    rw [hPeq]
    exact withDensity_prodLaw_collision (one_le_d_of_hs (Or.inl ⟨hs,hsd⟩)) hfc.2.2.1 hfc.1.continuous.measurable _
  exact ⟨q, hq, hqsym, hqmarg, h1, P₀, inferInstance, hcoll, hdom,
    fun k hk hk1 hkK => hK k (Finset.mem_Icc.2 ⟨hk1, hkK⟩) hk, hE1, hE2, hsurv, hmeas,
    hT,hRp,hqE,hqT,hqK,(fun i => entropy_cost h1 hγ0 hγ1 hδ0.le (hR i) (hO i) (hqO i)),hCq,hPot,rfl⟩

end KineticRiesz.Impl.LaneH.GibbsUltra
