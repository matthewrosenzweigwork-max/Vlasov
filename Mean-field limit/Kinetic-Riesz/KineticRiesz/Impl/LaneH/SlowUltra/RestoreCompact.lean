module
public import KineticRiesz.Impl.LaneH.SlowUltra.ProductEnergy
public import KineticRiesz.Impl.LaneH.SlowUltra.MixObservation
public import KineticRiesz.LaneG.FailureSmoothN
public import KineticRiesz.LaneG.FailureRestoreKL
public import KineticRiesz.LaneG.FailureAssemblyChain
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneF
open KineticRiesz.LaneG (IsCcProbDensity densLaw timeOne isOpen_noCollision)
open KineticRiesz.LaneG.Scaling
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneF InformationTheory
open scoped ContDiff ENNReal NNReal
variable {d : ℕ}

theorem withDensity_bounded_shape {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {C : ℝ≥0∞} (hC : C ≠ ⊤) (hC0 : C ≠ 0)
    (h : Q ≤ C • P) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc 0 C.toReal) ∧
      Q = P.withDensity (fun x => ENNReal.ofReal (g x)) := by
  let g := fun x => min (Q.rnDeriv P x).toReal C.toReal
  refine ⟨g, (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const,
    fun x => ⟨le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg,min_le_right _ _⟩,?_⟩
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ (restore_ac_of_le_smul h)]
  apply withDensity_congr_ae
  filter_upwards [restore_rnDeriv_le_of_le_smul Q P hC0 hC h] with x hx
  exact (by dsimp only [g]; rw [min_eq_left (ENNReal.toReal_mono hC hx),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hC hx)])

theorem smooth_test_as_lintegral {N : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hN : 0 < N) {q : Config d N → ℝ} (hq : IsProbDens q)
    {φ : Pos d → ℝ} (hφ : Continuous φ) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    ENNReal.ofReal (∫ Z, φ (phaseAtOne s Z ⟨0,hN⟩).1 ∂densLaw q) =
      ∫⁻ Z, ENNReal.ofReal (c9Test s φ ⟨0,hN⟩ Z) ∂densLaw q := by
  have hQc : ∀ᵐ Z ∂densLaw q, NoCollision Z := ae_noCollision_densLaw (by omega : 1 ≤ d) q
  have hI : IsProbabilityMeasure (densLaw q) := by
    constructor
    rw [densLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hq.2.1 (ae_of_all _ hq.1),hq.2.2,ENNReal.ofReal_one]
  let v : Fin N := ⟨0,hN⟩
  have hM1 : Measurable (fun Z : Config d N => φ (Z v).1) :=
    hφ.measurable.comp (measurable_fst.comp (measurable_pi_apply v))
  have hM2 : AEMeasurable (phaseAtOne (d := d) (N := N) s) (densLaw q) :=
    aemeasurable_particlePath hs.le (by omega : 1 ≤ d) q
  have hM : AEMeasurable (fun Z : Config d N => φ (phaseAtOne s Z v).1) (densLaw q) :=
    hM1.comp_aemeasurable hM2
  have ht : Integrable (fun Z : Config d N => φ (phaseAtOne s Z ⟨0,hN⟩).1) (densLaw q) :=
    Integrable.of_bound hM.aestronglyMeasurable 1 (ae_of_all _ fun Z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hφ01 _).1]; exact (hφ01 _).2)
  rw [ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun _ => (hφ01 _).1)]
  exact lintegral_congr_ae (hQc.mono fun Z hz => congrArg ENNReal.ofReal ((c9Test_eq _ _ hz).symm))

/-- Apply the original first-marginal restoration and exact compact
smoothing to unit-time raw laws. All inequalities concern that same law. -/
theorem restore_compact_stage {s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) {f : Phase d → ℝ}
    (hf : IsCcProbDensity f) (hfin : VlasovEnergyFinite s f)
    {N : ℕ} (hN : 0 < N) (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (hPs : IsSymmetric P) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hC0 : C ≠ 0) (hPdom : P ≤ C • prodLaw f N)
    {γ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η)
    (hdom : (ENNReal.ofReal (1-γ) • P).map (fun Z => Z ⟨0,hN⟩) ≤ densMeas f)
    {φ : Pos d → ℝ} (hφ : Continuous φ) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hKL : klDiv P (prodLaw f N) ≠ ⊤) :
    let R := restoreQ hN f (ENNReal.ofReal (1-γ) • P) γ
    ∃ q : Config d N → ℝ, IsSmoothSymCompactLaw q ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas f) ∧
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s f| ∂(densLaw q)) ≤
         (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s f| ∂R) + ENNReal.ofReal η ∧
      (∫ Z, φ (phaseAtOne s Z ⟨0,hN⟩).1 ∂(densLaw q)) ≤
         (∫ Z, φ (phaseAtOne s Z ⟨0,hN⟩).1 ∂P) + γ + η ∧
      (∀ k (hk : k ≤ N),
        klDiv (margLE k hk (densLaw q)) (prodLaw f k) ≤ klDiv (margLE k hk P) (prodLaw f k) +
          ENNReal.ofReal ((k:ℝ)*γ*Real.log (1/γ)) + ENNReal.ofReal η) ∧
      klDiv (densLaw q) (prodLaw f N) ≤ klDiv P (prodLaw f N) +
          ENNReal.ofReal ((N:ℝ)*γ*Real.log (1/γ)) + ENNReal.ofReal η := by
  intro R
  have hfP := isProbDensity_of_isCcProbDensity hf
  have := LaneE.densMeas_isProbabilityMeasure hfP
  have := LaneE.prodLaw_isProbabilityMeasure hfP N
  obtain ⟨g,hgm,hgC,heq⟩ := withDensity_bounded_shape (prodLaw f N) P hC hC0 hPdom
  obtain ⟨gR,hgRm,hgRC,hR,hRp,hRs,hRm⟩ := restoreQ_shape hN hfP hgm hgC
    (heq ▸ inferInstanceAs (IsProbabilityMeasure P)) (heq ▸ hPs)
    hγ0 hγ1 (heq ▸ hdom)
  have hRq : R = (prodLaw f N).withDensity (fun Z => ENNReal.ofReal (gR Z)) := by
    dsimp only [R]
    rw [heq]
    exact hR
  have hRi := hRq.symm ▸ hRp
  have hi := ((mean_particleEnergy_prod_le hs hfP hf.1.continuous.measurable hfin N).1.sub
    (integrable_const (vlasovEnergy s f))).abs
  obtain ⟨q,hq,hqs,hqm,hEn,hObs,hMarg,hFull,_⟩ := smooth_for_N hs.le hf hN hgRm hgRC hRp hRs hRm
    _ hi hφ hφ01 hη
  rw [← hRq] at hEn hObs hMarg hFull
  have hqI : Integrable q := by
    by_contra h
    have he := hq.2.2.2
    rw [integral_undef h] at he
    exact zero_ne_one he
  have hqP : IsProbDens q := ⟨hq.2.2.1,hqI,hq.2.2.2⟩
  have hSm : IsSmoothSymCompactLaw q := ⟨hq.1,hq.2.1,hqP,hqs⟩
  have hPcoll : P {Z | ¬ NoCollision Z} = 0 := by
    apply ae_iff.1 ((restore_ac_of_le_smul hPdom).ae_le ?_)
    rw [← densLaw_prodDens hfP.1 hf.1.continuous.measurable]
    exact ae_noCollision_densLaw (by omega : 1 ≤ d) (prodDens f N)
  have hQobs := smooth_test_as_lintegral hd hs hN hqP hφ hφ01
  have hPM : AEMeasurable (fun Z => particlePath (odeField s 1) 1 Z timeOne) P := by
    have hnc : ∀ᵐ Z ∂P, NoCollision Z := ae_iff.2 hPcoll
    have hh := (continuousOn_particlePath (d := d) (N := N) hs.le).aemeasurable
      (μ := P) (isOpen_noCollision d N).measurableSet
    have he : P.restrict {Z | NoCollision Z} = P := Measure.restrict_eq_self_of_ae_mem hnc
    rwa [he] at hh
  have he1 : scaleMap (d := d) (N := N) 1 1 = id := by
    funext (Z : Config d N) (i : Fin N)
    simp only [scaleMap,one_smul,id_eq,Prod.mk.eta]
  have hO := c9_chain hs.le one_pos (lam := 1) (by simp) hN P hPcoll
    ((ae_iff.2 hPcoll).mono fun _ h => survivesUniquelyOn_of_noCollision hs.le h)
    hPM hφ hφ01 hγ1 (by simpa only [he1,Measure.map_id] using hRi)
  simp only [inv_one,one_smul,he1,Measure.map_id] at hO
  change (∫⁻ Z, ENNReal.ofReal (c9Test s φ ⟨0,hN⟩ Z) ∂R) ≤ ENNReal.ofReal (1-γ) *
    ENNReal.ofReal (∫ Z, φ (phaseAtOne s Z ⟨0,hN⟩).1 ∂P) + ENNReal.ofReal γ at hO
  have hObsN : 0 ≤ ∫ Z, φ (phaseAtOne s Z ⟨0,hN⟩).1 ∂P := integral_nonneg fun _ => (hφ01 _).1
  have hOb := hObs.trans (add_le_add_left hO _)
  rw [← hQobs] at hOb
  have h1γ : ENNReal.ofReal (1-γ) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  have hOb' := hOb.trans (add_le_add_left (add_le_add_left
    (mul_le_of_le_one_left' h1γ : ENNReal.ofReal (1-γ)*_ ≤
      ENNReal.ofReal (∫ Z, φ (phaseAtOne s Z ⟨0,hN⟩).1 ∂P)) _) _)
  rw [← ENNReal.ofReal_add hObsN hγ0.le,← ENNReal.ofReal_add (by positivity) hη.le] at hOb'
  have hObs' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hOb'
  have hPmass : (ENNReal.ofReal (1-γ) • P) univ = ENNReal.ofReal (1-γ) := by
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  have hklR (k : ℕ) (hk : k ≤ N) :
      klDiv (margLE k hk R) (prodLaw f k) ≤ klDiv (margLE k hk P) (prodLaw f k) +
        ENNReal.ofReal ((k:ℝ)*γ*Real.log (1/γ)) := by
    have hpmap : Measurable (fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hk i)) :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have hkfin : klDiv (margLE k hk P) (prodLaw f k) ≠ ⊤ := by
      have hh := klDiv_map_le P (prodLaw f N) hpmap
      have he : (prodLaw f N).map (fun Z i => Z (Fin.castLE hk i)) = prodLaw f k := by
        change margLE k hk (prodLaw f N) = _
        exact restore_margLE_pi (densMeas f) hk
      rw [he] at hh
      exact (hh.trans_lt hKL.lt_top).ne
    have hh := (restore_entropy_clause hN hfP hγ0 hγ1 hPmass hdom hk
      (by rwa [inv_smul_smul_ofReal _ hγ1])).1
    rw [inv_smul_smul_ofReal _ hγ1] at hh
    exact hh.trans (add_le_add_left (mul_le_of_le_one_left' h1γ) _)
  refine ⟨q,hSm,hqm,hEn,hObs',?_,?_⟩
  · intro k hk
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [margLE_add_eq_marg] at *
    exact (hMarg k n rfl).1.trans (add_le_add_left (hklR k hk) _)
  · have hh := hklR N le_rfl
    rw [margLE_self,margLE_self] at hh
    exact hFull.trans (add_le_add_left hh _)
end KineticRiesz.Impl.LaneH.SlowUltra
