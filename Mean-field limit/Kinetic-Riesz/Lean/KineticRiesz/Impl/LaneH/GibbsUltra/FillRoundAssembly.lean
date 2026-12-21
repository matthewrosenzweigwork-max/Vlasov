module
public import KineticRiesz.Ext.KRFinal.Assembly
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillRoundSlice
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillRestorePi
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
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.LaneF KineticRiesz.LaneH KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Round
  KineticRiesz.Pro.Round
open scoped ENNReal NNReal
variable {d L : ℕ}

theorem round_assembly_filled {s : ℝ} (hd : 2 ≤ d) (hs' : 0 < s) (hsd : s < d)
    {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) {lam a : ℝ} (ha : 0 < a)
    (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1)
    {φ₀ : Pos d → ℝ} (hφc : Continuous φ₀) (hφb : ∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1)
    {m : ℕ} (hm : 0 < m) {P : ℕ → (n : ℕ) → Measure (Config d (m * n))}
    (hsym : ∀ j n, IsSymmetric (P j n))
    (hprob : ∀ᶠ j in atTop, ∀ᶠ n in atTop, IsProbabilityMeasure (P j n))
    (hS : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∃ g : Config d (m * n) → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ Z, g Z ∈ Icc 0 C) ∧
        P j n = (prodLaw fc (m * n)).withDensity fun Z => ENNReal.ofReal (g Z))
    (hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ h1 : 1 ≤ m * n,
      (ENNReal.ofReal (1 - ε) • P j n).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc)
    (hK : ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∀ hk : k ≤ m * n,
        InformationTheory.klDiv (margLE k hk (P j n)) (prodLaw fc k) ≤ ENNReal.ofReal ε)
    (D : ℕ → Fin L → Phase d → Phase d) (hDm : ∀ N i, Measurable (D N i))
    (R : ℕ → Fin L → ℝ) (hR : ∀ N i, 0 ≤ R N i)
    (hO : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ i,
      observedEntropy (D (m * n) i) ((P j n).map (scaleMap a a))
        (pushDens (phaseScale d ha.ne' ha.ne') fc) ≤
        ENNReal.ofReal ((R (m * n) i + ε) * (m * n : ℕ)))
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∫⁻ Z, ENNReal.ofReal |(2 * ((m * n : ℕ) : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 -
          (kineticPart fc).toReal / 2| ∂(P j n) ≤ ENNReal.ofReal ε ∧
      ∫⁻ Z, ENNReal.ofReal |(((m * n : ℕ) : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.univ : Finset (Fin (m * n) × Fin (m * n))).filter (fun p => p.1 < p.2),
              rieszPotential s ((Z p.1).1 - (Z p.2).1) -
            ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2|
          ∂(P j n) ≤ ENNReal.ofReal ε)
    (keep : Fin L → Prop)
    (hFillRaw : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ i, keep i →
      ∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) (m*n)) (fun Z k => D (m*n) i (Z k))
        ((P j n).map (scaleMap a a)) ≤
          ENNReal.ofReal (potI s (pushDens (phaseScale d ha.ne' ha.ne') fc)/2 + ε))
    (hT : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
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
          1 / 2 + ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ i,
        observedEntropy (D N i) (densLaw (Q N)) (pushDens (phaseScale d ha.ne' ha.ne') fc) ≤
          ENNReal.ofReal ((R N i + ε) * N)) ∧
      (∀ N, ∃ c : ℝ≥0∞, c ≠ ∞ ∧ densLaw (Q N) ≤ c • prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ i, keep i →
        ∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw
          (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) (fun Z k => D N i (Z k))
          (densLaw (Q N)) ≤ ENNReal.ofReal (potI s (pushDens (phaseScale d ha.ne' ha.ne') fc)/2 + ε)) := by
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs',hsd⟩
  have hs0 : 0 ≤ s := hs'.le
  let f := pushDens (phaseScale d ha.ne' ha.ne') fc
  have hf₀ := isCcProbDensity_f₀ ha hfc
  have hf : IsProbDensity f := isProbDensity_of_isCcProbDensity hf₀
  obtain ⟨M,hM⟩ := spatialDensity_bounded hf₀.1.continuous hf₀.2.1
  have hW := modEnergyWellDefined_of_bounded hs' hsd hf hf₀.1.continuous.measurable hM
  have hpot0 := potI_nonneg hs' hf.1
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
      (∀ i, observedEntropy (D (m * n) i) ((P j n).map (scaleMap a a))
          (pushDens (phaseScale d ha.ne' ha.ne') fc) ≤
          ENNReal.ofReal ((R (m * n) i + 1 / ((k : ℝ) + 2)) * (m * n : ℕ))) ∧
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
        1 / 2 + 1 / ((k : ℝ) + 2)) ∧
      (∀ i, keep i → ∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw
        (prodLaw f (m*n)) (fun Z k => D (m*n) i (Z k)) ((P j n).map (scaleMap a a)) ≤
        ENNReal.ofReal (potI s f/2 + 1 / ((k : ℝ) + 2))) := by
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
    filter_upwards [hprob, hS,
      hD _ he, hKk, hO _ he, hE _ he, hT _ he, hFillRaw _ he]
      with j a1 a2 a3 a4 a5 a6 a7 a8
    filter_upwards [a1, a2, a3, a4, a5, a6, a7, a8] with n b1 b2 b3 b4 b5 b6 b7 b8
    exact ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩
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
              ENNReal.ofReal (1 / (((N / m : ℕ) : ℝ) + 1))) ∧ 
        (∀ i, observedEntropy (D N i) (densLaw q) (pushDens (phaseScale d ha.ne' ha.ne') fc) ≤
          ENNReal.ofReal ((R N i + (1 / ((κ (N / m) : ℝ) + 2) +
            1 / ((κ (N / m) : ℝ) + 2) * Real.log (1 / (1 / ((κ (N / m) : ℝ) + 2))) +
            1 / (((N / m : ℕ) : ℝ) + 1))) * N)) ∧
        (∃ c : ℝ≥0∞, c ≠ ∞ ∧ densLaw q ≤ c • prodLaw f N) ∧
        (∀ i, ∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw (prodLaw f N)
          (fun Z k => D N i (Z k)) (densLaw q) ≤
          (∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw (prodLaw f N)
            (fun Z k => D N i (Z k)) (restoreQ h1 f
              (ENNReal.ofReal (1 - 1 / ((κ (N / m) : ℝ) + 2)) • P₀.map (scaleMap a a))
              (1 / ((κ (N / m) : ℝ) + 2)))) + ENNReal.ofReal (1 / (((N / m : ℕ) : ℝ) + 1))) ∧
        ∀ i, keep i → ∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw
          (prodLaw f N) (fun Z k => D N i (Z k)) (P₀.map (scaleMap a a)) ≤
          ENNReal.ofReal (potI s f/2 + 1 / ((κ (N / m) : ℝ) + 2))) := by
    intro N
    by_cases hg : m ∣ N ∧ max n₁ 1 ≤ N / m ∧ NE ≤ N
    · obtain ⟨⟨n, rfl⟩, hn0, hNEn⟩ := hg
      rw [Nat.mul_div_cancel_left n hm] at hn0 ⊢
      obtain ⟨hPp, ⟨g, hgm, ⟨C', hgC⟩, hPeq⟩, hdom, hKk, hO1, ⟨hE1,hE2⟩,⟨hsurv,hmeas,hTT⟩,hPad⟩ := hn₁ n (le_of_max_le_left hn0)
      have hn1 : 1 ≤ n := le_of_max_le_right hn0
      have h1 : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm.ne' (by omega))
      have hγ0 : (0 : ℝ) < 1 / ((κ n : ℝ) + 2) := by positivity
      have hγ1 : 1 / ((κ n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (κ n)]
      obtain ⟨q,hq,hqsym,hqmarg,h1',P₀,hPP,hColl,hDi,hKi,hEi,hPi,hSur,hMe,hT',hPR,hEq,hC9,
        hKm,hOb,hCb,hFilled,hRawEq⟩ := round_slices_filled hs' hsd hfc ha hφc hφb (D _) (hDm _)
        (R _) (hR _) h1 (P (jj n) n) (hsym _ _) hgm hgC hPeq (K := κ n) hγ0 hγ1
        (δ := 1 / ((n : ℝ) + 1)) (by positivity) (hdom h1) (hNE _ hNEn) hW hKk hO1 hE1 hE2
        hsurv hmeas (hTT ⟨0, h1⟩)
      exact ⟨q, hq, hqsym, hqmarg, fun hb => absurd ⟨dvd_mul_right m n, hn0, hNEn⟩ hb,
        fun _ => ⟨h1',P₀,hPP,hColl,hDi,hKi,hEi,hPi,hSur,hMe,hT',hPR,hEq,hC9,hKm,hOb,hCb,hFilled,
          by
            rw [hRawEq]
            exact hPad⟩⟩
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
      (fun N => (densLaw_dyn_facts hs (Q N)).1) hev1 (fun N hg => ?_),
    ?_,?_,?_⟩
  · obtain ⟨h1, P₀, hP, -, s2, s3, -, -, -, -, -, -, -, -, s14, -, -, -, -⟩ := (hQ N).2.2.2.2 hg
    exact ⟨h1, P₀, hP, s2, s3, s14⟩
  · obtain ⟨h1, P₀, hP, s1, s2, -, s6, s7, -, -, -, -, s12, -, -, -, -, -, -⟩ := (hQ N).2.2.2.2 hg
    exact ⟨h1, P₀, hP, s1, s2, s6, s7, s12⟩
  · obtain ⟨h1, P₀, hP, s1, -, -, -, -, s8, s9, s10, s11, -, s13, -, -, -, -, -⟩ := (hQ N).2.2.2.2 hg
    exact ⟨h1, P₀, hP, s1, s8, s9, s10, s11, s13⟩
  · intro ε hε
    have ht := (hγ.add (tendsto_mul_log_one_div hγ)).add hδ
    rw [zero_add, zero_add] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with N hN i
    by_cases hg : m ∣ N ∧ max n₁ 1 ≤ N / m ∧ NE ≤ N
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ho, _, _, _⟩ := (hQ N).2.2.2.2 hg
      refine (ho i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
      exact add_le_add (le_refl _) (le_of_lt hN)
    · rw [(hQ N).2.2.2.1 hg, (th_round_oddN_patch d _ (isProbDensity_of_isCcProbDensity hf₀)).2.2.2.1
        _ (hDm N i) N]
      exact bot_le

  · intro N
    by_cases hg : m ∣ N ∧ max n₁ 1 ≤ N / m ∧ NE ≤ N
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hCap,_,_⟩ := (hQ N).2.2.2.2 hg
      exact hCap
    · refine ⟨1,by norm_num,?_⟩
      rw [one_smul,show densLaw (Q N) = prodLaw f N from hbad N hg]
  · intro ε hε
    obtain ⟨γ₀,hγ₀,hCor⟩ := restore_filledPotential_small hd hs' hsd hf hf₀.1.continuous hf₀.2.1
      (ε := ENNReal.ofReal (ε/3)) (ENNReal.ofReal_pos.mpr (by linarith))
    filter_upwards [hγ.eventually (eventually_lt_nhds hγ₀),
      hγ.eventually (eventually_le_nhds (show 0 < ε/3 by linarith)),
      hδ.eventually (eventually_le_nhds (show 0 < ε/3 by linarith)),eventually_ge_atTop (2:ℕ)]
      with N hγN hγe hδe hN i hi
    let γ := 1 / ((κ (N / m) : ℝ) + 2)
    let δ := 1 / (((N / m : ℕ) : ℝ) + 1)
    have hγ₀' : 0 < γ := hγ0 N
    have hδ₀' : 0 ≤ δ := hδ0 N
    have hε₀ : 0 ≤ ε/3 := by linarith
    have hPr : IsProbabilityMeasure (prodLaw f N) := LaneE.prodLaw_isProbabilityMeasure hf N
    by_cases hg : m ∣ N ∧ max n₁ 1 ≤ N / m ∧ NE ≤ N
    · obtain ⟨h1,P₀,hP,_,hDom,_,_,_,_,_,_,_,_,_,_,_,_,hSm,hBase⟩ := (hQ N).2.2.2.2 hg
      let S := P₀.map (scaleMap a a)
      have hPS : IsProbabilityMeasure S :=
        (Measure.isProbabilityMeasure_map_iff (measurable_scaleMap a a).aemeasurable).mpr hP
      have hdS : (ENNReal.ofReal (1-γ) • S).map (fun Z => Z ⟨0,h1⟩) ≤ densMeas f :=
        hdom_map_scale ha hfc.1.continuous.measurable h1 P₀ _ hDom
      have hh := hCor γ hγ₀' hγN (hγ1 N) N h1 S hdS (D N i) (hDm N i)
      refine (hSm i).trans ((add_le_add_left hh _).trans ((add_le_add_left
        (add_le_add_left (hBase i hi) _) _).trans ?_))
      change (ENNReal.ofReal (potI s f/2+γ)+ENNReal.ofReal (ε/3))+ENNReal.ofReal δ ≤
        ENNReal.ofReal (potI s f/2+ε)
      have hpos : 0 ≤ potI s f/2+γ := add_nonneg (div_nonneg hpot0 (by norm_num)) hγ₀'.le
      rw [← ENNReal.ofReal_add hpos hε₀,← ENNReal.ofReal_add (add_nonneg hpos hε₀) hδ₀']
      apply ENNReal.ofReal_le_ofReal
      change γ ≤ ε/3 at hγe
      change δ ≤ ε/3 at hδe
      linarith
    · have hfill : fillLaw (prodLaw f N) (fun Z k => D N i (Z k)) (prodLaw f N) = prodLaw f N :=
        fillLaw_same_measure _ (Measurable.of_eval fun k => (hDm N i).comp (measurable_pi_apply k))
      rw [show densLaw (Q N) = prodLaw f N from hbad N hg,hfill]
      have hEval : ∫ Z, Vpair s Z ∂margLE 2 hN (prodLaw f N) = potI s f := by
        have := LaneE.densMeas_isProbabilityMeasure hf
        rw [show margLE 2 hN (prodLaw f N) = prodLaw f 2 from
           KineticRiesz.Impl.LaneF.restore_margLE_pi (densMeas f) hN]
        exact (V_pair_prodLaw hs' hf hW (show (0 : Fin 2) ≠ 1 by decide)).2
      have ht := filledPotential_of_pair hf hs' hW hN (prodLaw f N)
        (LaneE.prodLaw_isSymmetric hf N) (D₀ := D N i) (hDm N i)
        (C := 1) (by rw [one_smul]) (by norm_num) 0 le_rfl
        (by rw [hfill,hEval,add_zero])
      rw [hfill] at ht
      exact ht.trans (ENNReal.ofReal_le_ofReal (by linarith))

end KineticRiesz.Impl.LaneH.GibbsUltra
