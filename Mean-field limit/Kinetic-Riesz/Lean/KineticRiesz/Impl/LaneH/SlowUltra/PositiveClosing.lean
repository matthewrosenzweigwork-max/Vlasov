module
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveTime
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveStageMixtureLimit
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveSmoothLaw
public import KineticRiesz.LaneG.FailureAssemblyEnergy

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.LaneG (IsCcProbDensity densLaw)
open KineticRiesz.LaneG.Scaling
open scoped ENNReal ContDiff BoundedContinuousFunction
variable {d N : ℕ}

theorem CompactStage.positiveLaw_prob_sym {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hs : 0 < s) (hsd : s < d) (hG : ContDiff ℝ ∞ G₀) (hGP : IsProbDensity G₀) (N : ℕ) :
    IsProbabilityMeasure (A.particlePositiveLaw N) ∧ IsSymmetric (A.particlePositiveLaw N) := by
  have := A.hπ
  have hB : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have hM := A.positiveEndLaw_measurable hs hsd hG N
  rw [← A.positiveEnd_bind_eq hs hsd hG hGP]
  refine ⟨⟨?_⟩,bind_isSymmetric _ hM (A.positiveEndLaw_symmetric hs hsd hGP N)⟩
  rw [Measure.bind_apply MeasurableSet.univ hM.aemeasurable]
  have he (w : PacketParams d A.L × Bool) : A.positiveEndLaw w N univ = 1 := by
    have := A.positiveEndLaw_prob hs hsd hGP N w
    exact measure_univ
  simp only [he,lintegral_const,measure_univ,mul_one]

theorem margLE_margLE_exact {j k : ℕ} (hj : j ≤ k) (hk : k ≤ N)
    (P : Measure (Config d N)) :
    margLE j hj (margLE k hk P) = margLE j (hj.trans hk) P := by
  have hjm : Measurable (fun (Z : Config d k) (i : Fin j) => Z (Fin.castLE hj i)) :=
    measurable_pi_iff.2 (fun _ => measurable_pi_apply _)
  have hkm : Measurable (fun (Z : Config d N) (i : Fin k) => Z (Fin.castLE hk i)) :=
    measurable_pi_iff.2 (fun _ => measurable_pi_apply _)
  unfold margLE
  rw [Measure.map_map hjm hkm]
  rfl

/-- Assemble one complete error column of the positive-Schwartz alternative,
including the physical terminal time and the same-law finite entropy budget. -/
theorem PreparedPositiveControlled.smooth_column {hd : 2 ≤ d} {s : ℝ}
    (P : PreparedPositiveControlled d hd s) (hs : 0 < s) (hsd : s < d)
    (hPOC : CompactPOC d s) {a : ℝ} (ha : 0 < a) (hr : P.T^2*a^(s+2) = 1)
    (k : ℕ) (hk : 0 < k) {θ Δ : ℝ} (hθ : 0 < θ) (hΔ : 0 < Δ) :
    let g := pushDens (phaseScale d ha.ne' (mul_pos ha P.hT).ne') P.f
    let φ' : Pos d → ℝ := fun x => P.φ (a⁻¹ • x)
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∃ q : Config d N → ℝ,
      IsSmoothSymCompactLaw q ∧
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂densLaw q) ≤ ENNReal.ofReal θ ∧
      (∀ hN : 0 < N, (∫ Z, φ' (phaseAtOne s Z ⟨0,hN⟩).1 ∂densLaw q) ≤ 1/2+Δ) ∧
      (∀ j ≤ k, ∀ hj : j ≤ N, klDiv (margLE j hj (densLaw q)) (prodLaw g j) ≤ ENNReal.ofReal θ) ∧
      klDiv (densLaw q) (prodLaw g N) ≤ ENNReal.ofReal ((N:ℝ)*B) := by
  intro g φ'
  let b := a*P.T
  have hb : 0 < b := mul_pos ha P.hT
  let D := phaseScale d ha.ne' hb.ne'
  have hgDef : g = pushDens D P.f := rfl
  obtain ⟨hg,hgP⟩ := phase_push_prob_positive D P.hf P.hfC.continuous.measurable P.hfPos
  have hgS : ContDiff ℝ ∞ g := contDiff_const.mul (P.hfC.comp D.symm.contDiff)
  have hφ' : Continuous φ' := P.hφs.continuous.comp (continuous_const_smul _)
  have hφB (z : Pos d) : 0 ≤ φ' z ∧ φ' z ≤ 1 := P.hφ01 _
  let E := vlasovEnergy s P.f
  have hE : 0 ≤ E := positive_vlasovEnergy_nonneg hs P.f
  let M := 1+b^2+(P.L:ℝ)*(1+2*(E+3))
  have hM1 : 1 ≤ M := by
    dsimp [M]
    have hn : 0 ≤ (P.L:ℝ)*(1+2*(E+3)) := by positivity
    linarith [sq_nonneg b]
  have hM : 0 < M := zero_lt_one.trans_le hM1
  let ε := min 1 (min (θ/(5*M)) (Δ/(3*M)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have h5 : 5*M*ε ≤ θ := by
    have he : ε ≤ θ/(5*M) := (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_comm (5*M) ε ▸ (le_div_iff₀ (by positivity)).1 he)
  have h3 : 3*M*ε ≤ Δ := by
    have he : ε ≤ Δ/(3*M) := (min_le_right _ _).trans (min_le_right _ _)
    exact (mul_comm (3*M) ε ▸ (le_div_iff₀ (by positivity)).1 he)
  obtain ⟨A,hA⟩ := P.stages k ε hε
  obtain ⟨C,hC,hFlog⟩ := P.hflog
  obtain ⟨B,hB,hFull,hBlock⟩ := A.positiveEnd_stage_entropy hA hk hs hsd hPOC
    P.hGC P.hGK P.hG P.hf P.hfC.continuous P.hfPos hC hFlog
  obtain ⟨U,hU,hVol⟩ := A.particlePositiveLaw_dom_volume hA hs hsd P.hGC P.hGK P.hG
  have hDyn := A.positive_particle_energy_and_observation hs hsd hε.le P.hGC P.hGK P.hG
    P.hT.le hε P.hφ01 P.hφPair P.hL
  obtain ⟨hgf,hgE⟩ := unit_time_energy hs P.hT ha hr P.hf P.hfC.continuous.measurable A.hEf
  change vlasovEnergy s g = b^2 * E at hgE
  refine ⟨B+2*ε,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop k,hDyn,hBlock ε hε]
    with N hN hNk hDynN hK
  let Q := A.particlePositiveLaw N
  let R := Q.map (scaleMap a b)
  let i : Fin N := ⟨0,hN⟩
  obtain ⟨hQP,hQS⟩ := A.positiveLaw_prob_sym hs hsd P.hGC P.hG N
  have hRP : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scaleMap _ _).aemeasurable).2 hQP
  have hRS : IsSymmetric R := isSymmetric_map_scaleMap hQS
  obtain ⟨V,hV,hRV⟩ := scale_volume_cap ha.ne' hb.ne' (pow_pos hU N) (hVol N)
  have hProd := LaneE.prodLaw_isProbabilityMeasure P.hf N
  have hgProd := LaneE.prodLaw_isProbabilityMeasure hg N
  have hQfin : klDiv Q (prodLaw P.f N) ≠ ⊤ := ((hFull N).trans_lt ENNReal.ofReal_lt_top).ne
  have hRKL : klDiv R (prodLaw g N) = klDiv Q (prodLaw P.f N) := by
    rw [hgDef,← prodLaw_map_scaleMap P.hfC.continuous.measurable N ha.ne' hb.ne']
    exact klDiv_map_scaleMap ha.ne' hb.ne' Q (prodLaw P.f N)
  have hRfin : klDiv R (prodLaw g N) ≠ ⊤ := hRKL.trans_ne hQfin
  have hRk : klDiv (margLE k hNk R) (prodLaw g k) ≤ ENNReal.ofReal (ε+ε) := by
    rw [hgDef,klDiv_margLE_scale_two ha.ne' hb.ne' P.hf P.hfC.continuous.measurable hNk]
    exact hK hNk
  have hQNC : ∀ᵐ Z ∂Q, NoCollision Z :=
    (klDiv_ne_top_iff.1 hQfin).1.ae_le
      (ae_iff.2 (prodLaw_noCollision_measure_zero (by omega : 1 ≤ d) P.hf P.hfC.continuous.measurable N))
  let tE := fun Z : Config d N => |particleEnergy s Z-vlasovEnergy s g|
  have htE : Measurable tE := ((particleEnergy_measurable s N).sub_const _).abs
  have hRE : (∫⁻ Z, ENNReal.ofReal (tE Z) ∂R) ≤ ENNReal.ofReal (b^2*(2*ε+ε)) := by
    dsimp only [R,tE]
    rw [hgE,unit_time_energy_error_map hs P.hT ha hr,ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_right hDynN.1 _
  have htEI : Integrable tE R :=
    (lintegral_ofReal_ne_top_iff_integrable htE.aestronglyMeasurable (ae_of_all _ (fun _ => abs_nonneg _))).1
      (hRE.trans_lt ENNReal.ofReal_lt_top).ne
  let tO := c9Test s φ' i
  have htO : Measurable tO := measurable_c9Test hs.le hφ' i
  have htOB (Z : Config d N) : 0 ≤ tO Z ∧ tO Z ≤ 1 := c9Test_mem hφB i Z
  have hIntegral (μ : Measure (Config d N)) [IsProbabilityMeasure μ] : Integrable tO μ :=
    Integrable.of_bound htO.aestronglyMeasurable 1 (ae_of_all _ fun Z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (htOB Z).1]; exact (htOB Z).2)
  have hObs : (∫ Z, tO Z ∂R) ≤ 1/2 + P.L*A.h*(1+2*(E+2*ε+ε)) := by
    rw [unit_time_observable_map hs P.hT ha hr P.hφs.continuous i Q hQNC]
    exact hDynN.2 i
  let tests : Fin 2 → Config d N → ℝ := ![tE,tO]
  have hTest0 (l : Fin 2) (Z : Config d N) : 0 ≤ tests l Z := by
    fin_cases l
    · exact abs_nonneg _
    · exact (htOB Z).1
  have hTestM (l : Fin 2) : Measurable (tests l) := by
    fin_cases l
    · exact htE
    · exact htO
  have hTestI (l : Fin 2) : Integrable (tests l) R := by
    fin_cases l
    · exact htEI
    · exact hIntegral R
  have hTestP (u : Phase d → ℝ) (hu : IsCcProbDensity u) (l : Fin 2) :
      Integrable (tests l) (prodLaw u N) := by
    have hup := isProbDensity_of_isCcProbDensity hu
    have := LaneE.prodLaw_isProbabilityMeasure hup N
    fin_cases l
    · have hF := vlasovEnergyFinite_of_cc (Or.inl ⟨hs,hsd⟩) hup hu.1.continuous hu.2.1
      exact (((mean_particleEnergy_prod_le hs hup hu.1.continuous.measurable hF N).1).sub
        (integrable_const _)).abs
    · exact hIntegral _
  obtain ⟨q,hq,hqS,⟨u,hu,cap,hcap0,hcap⟩,hqTest,hqk,hqFull⟩ := positive_reference_smooth_law hd hg hgS hgP R hRS hV hRV hRfin
    tests hTest0 hTestM hTestI hTestP hε
  have hEq : IsProbDens q := by
    refine ⟨hq.2.2.1,?_,hq.2.2.2⟩
    by_contra h
    have he := integral_undef h
    rw [hq.2.2.2] at he
    norm_num at he
  have hqPr : IsProbabilityMeasure (densLaw q) := by
    constructor
    rw [densLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hEq.2.1 (ae_of_all _ hEq.1),hEq.2.2,ENNReal.ofReal_one]
  have hqEi : Integrable tE (densLaw q) := by
    have huP := isProbDensity_of_isCcProbDensity hu
    have := LaneE.prodLaw_isProbabilityMeasure huP N
    have hF := vlasovEnergyFinite_of_cc (Or.inl ⟨hs,hsd⟩) huP hu.1.continuous hu.2.1
    have hU : Integrable tE (prodLaw u N) :=
      (((mean_particleEnergy_prod_le hs huP hu.1.continuous.measurable hF N).1).sub
        (integrable_const _)).abs
    exact (hU.smul_measure hcap0).mono_measure hcap
  have hqTestE : (∫ Z, tE Z ∂densLaw q) ≤ (∫ Z, tE Z ∂R) + 2*ε := hqTest 0
  have hqTestO : (∫ Z, tO Z ∂densLaw q) ≤ (∫ Z, tO Z ∂R) + 2*ε := hqTest 1
  have htR : (∫ Z, tE Z ∂R) ≤ b^2*(2*ε+ε) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRE
    rw [← ofReal_integral_eq_lintegral_ofReal htEI (ae_of_all _ (fun _ => abs_nonneg _)),
      ENNReal.toReal_ofReal (integral_nonneg (fun _ => abs_nonneg _)),
      ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh
  refine ⟨q,⟨hq.1,hq.2.1,hEq,hqS⟩,?_,?_,?_,?_⟩
  · change (∫⁻ Z, ENNReal.ofReal (tE Z) ∂densLaw q) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hqEi (ae_of_all _ fun _ => abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hMb : b^2 ≤ M := by dsimp [M]; linarith [mul_nonneg P.L.coe_nonneg (by positivity : 0 ≤ 1+2*(E+3))]
    linarith [hqTestE,htR,h5,mul_le_mul_of_nonneg_right hMb hε.le,
      mul_le_mul_of_nonneg_right hM1 hε.le]
  · intro hn
    have hNC := ae_noCollision_densLaw (by omega : 1 ≤ d) q
    have he : (∫ Z, tO Z ∂densLaw q) =
        ∫ Z, φ' (phaseAtOne s Z ⟨0,hn⟩).1 ∂densLaw q := by
      apply integral_congr_ae
      filter_upwards [hNC] with Z hZ
      exact c9Test_eq _ _ hZ
    rw [← he]
    have hU : (P.L:ℝ)*A.h*(1+2*(E+2*ε+ε)) ≤ (P.L:ℝ)*(1+2*(E+3))*ε := by
      rw [mul_right_comm (P.L:ℝ) A.h, mul_assoc (P.L:ℝ),mul_assoc (P.L:ℝ)]
      apply mul_le_mul_of_nonneg_left _ P.L.coe_nonneg
      exact mul_le_mul (by linarith) A.hsmall.le A.hpos.le (by positivity)
    have hUM : (P.L:ℝ)*(1+2*(E+3)) ≤ M := by dsimp [M]; nlinarith
    linarith [hqTestO,hObs,hU,h3,mul_le_mul_of_nonneg_right hUM hε.le,
      mul_le_mul_of_nonneg_right hM1 hε.le]
  · intro j hj hjN
    have hqPk : IsProbabilityMeasure (margLE k hNk (densLaw q)) := by unfold margLE; infer_instance
    have hm := margLE_klDiv_le_prod hg (margLE k hNk (densLaw q)) j hj
    rw [margLE_margLE_exact] at hm
    refine hm.trans ((hqk k hNk).trans ((add_le_add_left hRk _).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε+ε) (by positivity : 0 ≤ 2*ε)]
    exact ENNReal.ofReal_le_ofReal (by linarith [h5,mul_le_mul_of_nonneg_right hM1 hε.le])
  · refine hqFull.trans ((add_le_add_left (hRKL.le.trans (hFull N)) _).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (N:ℝ)*B) (by positivity : 0 ≤ 2*ε)]
    apply ENNReal.ofReal_le_ofReal
    have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    nlinarith

end KineticRiesz.Impl.LaneH.SlowUltra
