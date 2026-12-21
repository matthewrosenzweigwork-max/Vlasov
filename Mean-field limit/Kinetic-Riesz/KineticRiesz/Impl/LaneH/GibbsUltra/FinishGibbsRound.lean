module
public import KineticRiesz.Ext.KRFinal.Mesh
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillRoundAssembly
public import KineticRiesz.Impl.LaneH.GibbsUltra.ObservedUpper
public import KineticRiesz.Frozen.LaneH.PhaseAtOne
public import KineticRiesz.Frozen.LaneH.LawSeq
public import KineticRiesz.Frozen.LaneH.IsProbDens
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz.LaneG KineticRiesz.LaneG.Scaling
  KineticRiesz.Pro.Round KineticRiesz.LaneF KineticRiesz.LaneH KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.Round
open scoped ENNReal NNReal ContDiff
variable {d : ℕ}

theorem finish_gibbs_round {s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < d)
    {fc : Phase d → ℝ} (hfc : IsCcProbDensity fc) {lam a : ℝ} (ha : 0 < a)
    (hrel : lam * 1 ^ 2 * a ^ (s + 2) = 1)
    {φ₀ : Pos d → ℝ} (hφc : Continuous φ₀) (hφb : ∀ x, 0 ≤ φ₀ x ∧ φ₀ x ≤ 1)
    (α b : ℝ) {P : ℕ → (n : ℕ) → Measure (Config d (2 * n))}
    (hsym : ∀ j n, IsSymmetric (P j n))
    (hprob : ∀ᶠ j in atTop, ∀ᶠ n in atTop, IsProbabilityMeasure (P j n))
    (hS : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∃ g : Config d (2 * n) → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ Z, g Z ∈ Icc 0 C) ∧
        P j n = (prodLaw fc (2 * n)).withDensity fun Z => ENNReal.ofReal (g Z))
    (hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ h1 : 1 ≤ 2 * n,
      (ENNReal.ofReal (1 - ε) • P j n).map (fun Z => Z ⟨0, h1⟩) ≤ densMeas fc)
    (hK : ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∀ hk : k ≤ 2 * n,
        InformationTheory.klDiv (margLE k hk (P j n)) (prodLaw fc k) ≤ ENNReal.ofReal ε)
    (C : ℝ) (hC : 0 ≤ C)
    (hfull : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      InformationTheory.klDiv (P j n) (prodLaw fc (2*n)) ≤
        ENNReal.ofReal (C * ((2*n:ℕ) : ℝ) * Real.log ((2*n:ℕ) : ℝ)))
    (hobs : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ I,
      observedEntropy (roundX I ((((2*n:ℕ) : ℝ) ^ (-b)) / a)) (P j n) fc ≤ ENNReal.ofReal (ε * (2*n:ℕ)) ∧
      observedEntropy (roundV I ((((2*n:ℕ) : ℝ) ^ (α-b)) / a)) (P j n) fc ≤ ENNReal.ofReal (ε * (2*n:ℕ)))
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∫⁻ Z, ENNReal.ofReal |(2 * ((2 * n : ℕ) : ℝ))⁻¹ * ∑ i, ‖(Z i).2‖ ^ 2 -
          (kineticPart fc).toReal / 2| ∂(P j n) ≤ ENNReal.ofReal ε ∧
      ∫⁻ Z, ENNReal.ofReal |(((2 * n : ℕ) : ℝ) ^ 2)⁻¹ *
            ∑ p ∈ (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))).filter (fun p => p.1 < p.2),
              rieszPotential s ((Z p.1).1 - (Z p.2).1) -
            ((interactionPos s fc).toReal - (interactionNeg s fc).toReal) / 2|
          ∂(P j n) ≤ ENNReal.ofReal ε)
    (hFill : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ I : Finset (Fin d),
      ∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw
        (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) (2*n))
        (fun Z k => roundX I (((2*n:ℕ):ℝ)^(-b)) (Z k)) ((P j n).map (scaleMap a a)) ≤
          ENNReal.ofReal (potI s (pushDens (phaseScale d ha.ne' ha.ne') fc)/2 + ε))
    (hT : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (∀ᵐ Z ∂(P j n), SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) (P j n) ∧
      ∀ i : Fin (2 * n), ∫ Z, φ₀ ((particlePath (odeField s lam) 1 Z timeOne) i).1 ∂(P j n) ≤
        1 / 2 + ε) :
    ∃ Q : (N : ℕ) → Config d N → ℝ,
          (∀ N, ContDiff ℝ ∞ (Q N) ∧ IsProbDens (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
          InitCond (pushDens (phaseScale d ha.ne' ha.ne') fc) (lawSeq Q) ∧ EnergyCond s (pushDens (phaseScale d ha.ne' ha.ne') fc) (lawSeq Q) ∧
          (∀ N, AEMeasurable (phaseAtOne (d := d) (N := N) s) (lawSeq Q N)) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → ∀ h : 0 < N,
            ∫ Z, φ₀ (a⁻¹ • (phaseAtOne s Z ⟨0, h⟩).1) ∂(lawSeq Q N) ≤ 1 / 2 + ε) ∧
          (∃ C : ℝ, ∀ᶠ N : ℕ in atTop, InformationTheory.klDiv (lawSeq Q N) (prodLaw (pushDens (phaseScale d ha.ne' ha.ne') fc) N) ≤
            ENNReal.ofReal (C * N * Real.log N)) ∧
          (∀ Iplus : Finset (Fin d), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            observedEntropy (roundX Iplus ((N : ℝ) ^ (-b))) (lawSeq Q N) (pushDens (phaseScale d ha.ne' ha.ne') fc) ≤ ENNReal.ofReal (ε * N) ∧
            observedEntropy (roundV Iplus ((N : ℝ) ^ (α - b))) (lawSeq Q N) (pushDens (phaseScale d ha.ne' ha.ne') fc) ≤ ENNReal.ofReal (ε * N)) ∧
          (∀ B : ℝ, EqGibbs s (pushDens (phaseScale d ha.ne' ha.ne') fc) (lawSeq Q) B) ∧
          ∀ B : ℝ, ∀ Iplus : Finset (Fin d), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
            ∀ β ∈ Set.Icc (0 : ℝ) B,
            observedGibbsEntropy s (roundX Iplus ((N : ℝ)^(-b))) (lawSeq Q N)
              (pushDens (phaseScale d ha.ne' ha.ne') fc) β ≤ ENNReal.ofReal (ε*N) ∧
            observedGibbsEntropy s (roundV Iplus ((N : ℝ)^(α-b))) (lawSeq Q N)
              (pushDens (phaseScale d ha.ne' ha.ne') fc) β ≤ ENNReal.ofReal (ε*N) := by
  let e := Fintype.equivFin (Modes d)
  have hO : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ i,
      observedEntropy (mesh α b (2*n) (e.symm i)) ((P j n).map (scaleMap a a))
        (pushDens (phaseScale d ha.ne' ha.ne') fc) ≤
        ENNReal.ofReal ((rate C (2*n) (e.symm i) + ε) * (2*n : ℕ)) := by
    intro ε hε
    have := Impl.LaneF.restore_densMeas_isProb (isProbDensity_of_isCcProbDensity hfc)
    filter_upwards [hfull, hobs ε hε, hprob] with j hf ho hpr
    filter_upwards [hf, ho, hpr] with n h1 h2 hp i
    rcases e.symm i with _ | ⟨(_|_),I⟩
    · rw [mesh, observedEntropy_map_scale ha (Dc := id) measurable_id measurable_id
        (fun _ => rfl) _ hfc.1.continuous.measurable, obs_id, rate]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (2*n))]
    · rw [mesh, observedEntropy_roundX_scale ha _ _ _ hfc.1.continuous.measurable,
        rate, zero_add]
      exact (h2 I).1
    · rw [mesh, observedEntropy_roundV_scale ha _ _ _ hfc.1.continuous.measurable,
        rate, zero_add]
      exact (h2 I).2
  let f := pushDens (phaseScale d ha.ne' ha.ne') fc
  let keep := fun i : Fin (Fintype.card (Modes d)) => ∃ I, e.symm i = some (false,I)
  have hkeep : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ i, keep i →
      ∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw (prodLaw f (2*n))
        (fun Z k => mesh α b (2*n) (e.symm i) (Z k)) ((P j n).map (scaleMap a a)) ≤
          ENNReal.ofReal (potI s f/2+ε) := by
    intro ε hε
    filter_upwards [hFill ε hε] with j hj
    filter_upwards [hj] with n hn i hi
    obtain ⟨I,hI⟩ := hi
    rw [hI]
    exact hn I
  obtain ⟨Q,hr,hi,he,-,hm,hg,hh,hCap,hFilled⟩ := round_assembly_filled hd hs hsd hfc ha
    hrel hφc hφb (by decide : 0 < 2) hsym hprob hS hD hK (fun N i => mesh α b N (e.symm i))
    (fun N i => mesh_meas _ _ _ _) (fun N i => rate C N (e.symm i))
    (fun N i => rate_nn hC _ _) hO hE keep hkeep hT
  have hFull : ∀ᶠ N in atTop, klDiv (lawSeq Q N) (prodLaw f N) ≤ ENNReal.ofReal ((C+1)*N*Real.log N) := by
    filter_upwards [hh 1 one_pos,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)] with N hN hl
    have hk := hN (e none)
    rw [e.symm_apply_apply,mesh,obs_id,rate] at hk
    refine hk.trans (ENNReal.ofReal_le_ofReal ?_)
    change (1 : ℝ) ≤ Real.log N at hl
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (Nat.cast_nonneg (α := ℝ) N)]
  have hObs (I : Finset (Fin d)) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ N : ℕ in atTop, observedEntropy (roundX I ((N:ℝ)^(-b))) (lawSeq Q N) f ≤ ENNReal.ofReal (ε*N) ∧
        observedEntropy (roundV I ((N:ℝ)^(α-b))) (lawSeq Q N) f ≤ ENNReal.ofReal (ε*N) := by
    filter_upwards [hh ε hε] with N hN
    have hx := hN (e (some (false,I)))
    have hv := hN (e (some (true,I)))
    simp only [e.symm_apply_apply,mesh,rate,zero_add] at hx hv
    exact ⟨hx,hv⟩
  have : ∀ N, IsProbabilityMeasure (lawSeq Q N) := by
    intro N
    obtain ⟨⟨_,_,hpos,hint⟩,_⟩ := hr N
    have hInt : Integrable (Q N) := by
      by_contra h
      rw [integral_undef h] at hint
      exact zero_ne_one hint
    constructor
    rw [lawSeq,densLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hpos),hint,ENNReal.ofReal_one]
  have hfcc : IsCcProbDensity f := isCcProbDensity_f₀ ha hfc
  have hf := isProbDensity_of_isCcProbDensity hfcc
  have hfm := hfcc.1.continuous.measurable
  obtain ⟨M,hM⟩ := spatialDensity_bounded hfcc.1.continuous hfcc.2.1
  have hW := modEnergyWellDefined_of_bounded hs hsd hf hfm hM
  have hCap' : ∀ᶠ N in atTop, ∃ c : ℝ≥0∞, c ≠ (⊤:ℝ≥0∞) ∧ lawSeq Q N ≤ c • prodLaw f N :=
    Eventually.of_forall hCap
  have hKL : ∀ᶠ N in atTop, klDiv (lawSeq Q N) (prodLaw f N) ≠ (⊤:ℝ≥0∞) :=
    hFull.mono fun _ h => ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hcSym : ∀ N, IsSymmetric (lawSeq Q N) := fun N => (hr N).2
  refine ⟨Q,?_,hi,he,hm,fun ε hε => gap_even (φ := fun x => φ₀ (a⁻¹ • x)) (hg ε hε),
    ⟨C+1,hFull⟩,hObs,eqGibbs_of_initCond hs hsd hf hfm hM hW (lawSeq Q) hcSym hi he hKL,?_⟩
  · intro N
    obtain ⟨⟨hq,hc,hpos,hint⟩,hsy⟩ := hr N
    exact ⟨hq,⟨hpos,(by by_contra h; rw [integral_undef h] at hint; exact zero_ne_one hint),hint⟩,hsy⟩
  · intro B I ε hε
    have hx (δ : ℝ) (hδ : 0 < δ) := (hObs I δ hδ).mono fun _ h => h.1
    have hv (δ : ℝ) (hδ : 0 < δ) := (hObs I δ hδ).mono fun _ h => h.2
    have hp (δ : ℝ) (hδ : 0 < δ) :
        ∀ᶠ N in atTop, ∫⁻ Z, ENNReal.ofReal (particlePotential s Z) ∂fillLaw
          (prodLaw f N) (fun Z k => roundX I ((N:ℝ)^(-b)) (Z k)) (lawSeq Q N) ≤
          ENNReal.ofReal (potI s f/2+δ) := by
      filter_upwards [hFilled δ hδ] with N hN
      have h := hN (e (some (false,I))) ⟨I,e.symm_apply_apply _⟩
      simpa only [e.symm_apply_apply,mesh,f,lawSeq] using h
    filter_upwards [observed_roundX_gibbs hs hsd hf hfm hM hW (lawSeq Q) hcSym hi hCap' I
      (fun N => (N:ℝ)^(-b)) hx hp B ε hε,
      observed_roundV_gibbs hs hsd hf hfm hM hW (lawSeq Q) hcSym hi he hCap' I
      (fun N => (N:ℝ)^(α-b)) hv B ε hε] with N hX hV β hβ
    exact ⟨hX β hβ,hV β hβ⟩

end KineticRiesz.Impl.LaneH.GibbsUltra
