module
public import KineticRiesz.Impl.LaneH.SlowUltra.ScaledRaw
public import KineticRiesz.Impl.LaneH.SlowUltra.RestoreCompact
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneF
open KineticRiesz.LaneG (IsCcProbDensity densLaw)
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG.Scaling InformationTheory
open scoped ENNReal NNReal ContDiff
variable {d : ℕ}

theorem CompactStage.smooth_assembly {s T ε : ℝ} (hd : 3 ≤ d) (hs : 0 < s)
    (hT : 0 < T) (hlife : EqLifeRange d s) (hε : 0 < ε)
    {f G₀ : Phase d → ℝ} (hf : IsCcProbDensity f) (hG : IsProbDensity G₀) {k : ℕ}
    (t : CompactStage (by omega : 2 ≤ d) s f G₀ k ε)
    {ψ χ φ : Pos d → ℝ} {L : ℝ≥0} (hψ : LipschitzWith L ψ) (hψc : HasCompactSupport ψ)
    (hodd : ∀ x, ψ (swapFirstTwo (by omega : 2 ≤ d) x) = -ψ x)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ1 : ∀ x, χ x ≤ 1)
    {ca : ℝ} (hca : 0 ≤ ca) (hφ : φ = fun x => ca*ψ x + χ x/2)
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hPOC : ∀ (g : Phase d → ℝ) (F : ℝ → Phase d → ℝ),
      IsProbDensity g → ContDiff ℝ ∞ g → HasCompactSupport g → IsUniqueSmoothSol s g 0 T F →
      Tendsto (productMeanAt s hT.le (fun z => φ z.1) g) atTop (𝓝 (∫ z, φ z.1 * F T z)))
    {a γ η δ εR : ℝ} (ha : 0 < a) (hr : T^2 * a^(s+2) = 1)
    (hγε : ε ≤ γ) (hγ1 : γ < 1) (hη : 0 < η) (hδ : 0 < δ) (hεR : 0 ≤ εR)
    (hErest : ∀ (N : ℕ) (hN : 0 < N) (Q : Measure (Config d N)) [IsProbabilityMeasure Q],
      let g := pushDens (phaseScale d ha.ne' (mul_pos ha hT).ne') f
      (ENNReal.ofReal (1-γ) • Q).map (fun Z => Z ⟨0,hN⟩) ≤ densMeas g →
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g|
        ∂(restoreQ hN g (ENNReal.ofReal (1-γ) • Q) γ)) ≤
        (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂Q) + ENNReal.ofReal εR) :
    let g := pushDens (phaseScale d ha.ne' (mul_pos ha hT).ne') f
    let φ' : Pos d → ℝ := fun x => φ (a⁻¹ • x)
    ∃ C : ℝ, ∀ᶠ N in atTop, ∃ q : Config d N → ℝ,
      IsSmoothSymCompactLaw q ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas g) ∧
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂(densLaw q)) ≤
        ENNReal.ofReal ((a*T)^2*(ε+δ) + εR + η) ∧
      (∀ hN : 0 < N, (∫ Z, φ' (phaseAtOne s Z ⟨0,hN⟩).1 ∂densLaw q) ≤
        1/2 + ca*(L:ℝ)*t.h*(1+2*(vlasovEnergy s f+2*ε)) + δ + γ + η) ∧
      (∀ j ≤ k, ∀ hj : j ≤ N,
        klDiv (margLE j hj (densLaw q)) (prodLaw g j) ≤
           ENNReal.ofReal (ε + (k:ℝ)*γ*Real.log (1/γ) + η)) ∧
      klDiv (densLaw q) (prodLaw g N) ≤ ENNReal.ofReal ((N:ℝ)*C) := by
  intro g φ'
  let b := a*T
  have hb : 0 < b := mul_pos ha hT
  let D := phaseScale d ha.ne' hb.ne'
  have hgDef : g = pushDens D f := rfl
  have hsd : s < d := by linarith [hlife.2.trans (min_le_left _ _)]
  have hγ : 0 < γ := hε.trans_le hγε
  have hfp := isProbDensity_of_isCcProbDensity hf
  have hfm := hf.1.continuous.measurable
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  have hg : IsCcProbDensity g := isCcProbDensity_pushDens D hf
  obtain ⟨hgf,hEg⟩ := unit_time_energy hs hT ha hr hfp hfm t.hEf
  change VlasovEnergyFinite s g at hgf
  change vlasovEnergy s g = b^2 * vlasovEnergy s f at hEg
  obtain ⟨C,hC,hProb,hSym,hDom,hFull,hMarg,hBlock,hEnergy⟩ := t.raw_facts hs hsd hG hfp hfm hε.le
  have hObs := t.rawObservation hd hs hT hlife hε.le hG hψ hψc hodd hχ hχc hχ1 hca hφ hφ01 hPOC ha hr
    hfp hfm hDom δ hδ
  have hlog : 0 ≤ Real.log (1/γ) := Real.log_nonneg ((one_le_div hγ).mpr hγ1.le)
  have hφc : Continuous φ := by rw [hφ]; exact (continuous_const.mul hψ.continuous).add (hχ.div_const 2)
  have hφc' : Continuous φ' := hφc.comp (continuous_const_smul _)
  have hφ01' (x : Pos d) : 0 ≤ φ' x ∧ φ' x ≤ 1 := hφ01 _
  refine ⟨Real.log (C:ℝ) + γ * Real.log (1/γ) + η,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),hObs,hEnergy δ hδ] with N hN hNobs hNenergy
  let P := (t.Q N).map (scaleMap a b)
  have := hProb N
  have : IsProbabilityMeasure P := inferInstance
  have hPs : IsSymmetric P := isSymmetric_map_scaleMap (hSym N)
  have hPd : P ≤ (C^N : ℝ≥0) • prodLaw g N :=
    prodLaw_map_dom_scale_two ha.ne' hb.ne' hfm (hDom N)
  have C0 : (↑(C^N) : ℝ≥0∞) ≠ 0 := by exact_mod_cast pow_ne_zero _ (zero_lt_one.trans_le hC).ne'
  have hPdom : (ENNReal.ofReal (1-γ) • P).map (fun Z => Z ⟨0,hN⟩) ≤ densMeas g := by
    rw [Measure.map_smul]
    · have hM := eval_map_dom_scale_two ha.ne' hb.ne' hfm ⟨0,hN⟩ (hMarg N ⟨0,hN⟩)
      intro A
      rw [Measure.smul_apply,smul_eq_mul]
      refine le_trans (b := ENNReal.ofReal (1-γ) * ((ENNReal.ofReal (1+ε) • densMeas g) A)) ?_ ?_
      · gcongr
      ·
        rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,← ENNReal.ofReal_mul (sub_nonneg.mpr hγ1.le)]
        have hc : (1-γ)*(1+ε) ≤ 1 := by nlinarith [mul_nonneg hγ.le hε.le]
        exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hc)
    · exact (measurable_pi_apply (⟨0,hN⟩ : Fin N)).aemeasurable
  have hKL : klDiv P (prodLaw g N) ≤ ENNReal.ofReal ((N:ℝ)*Real.log (C:ℝ)) := by
    have := LaneE.prodLaw_isProbabilityMeasure hfp N
    rw [hgDef,← prodLaw_map_scaleMap hfm N ha.ne' hb.ne']
    change klDiv ((t.Q N).map _) ((prodLaw f N).map _) ≤ _
    rw [klDiv_map_scaleMap ha.ne' hb.ne']
    exact hFull N
  let R := restoreQ hN g (ENNReal.ofReal (1-γ) • P) γ
  have hPR : (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂P) ≤
      ENNReal.ofReal (b^2*(ε+δ)) := by
    dsimp only [P]
    rw [hEg,unit_time_energy_error_map hs hT ha hr,ENNReal.ofReal_mul (sq_nonneg _)]
    gcongr
  have hE₀ : (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂R) ≤
      ENNReal.ofReal (b^2*(ε+δ)) + ENNReal.ofReal εR :=
    (hErest N hN P hPdom).trans (add_le_add_left hPR _)
  obtain ⟨q,hq,hqm,hqE,hqObs,hqB,hqFull⟩ := restore_compact_stage (by omega : 2 ≤ d) hs hg hgf hN P hPs
    ENNReal.coe_ne_top C0 hPd hγ hγ1 hη hPdom hφc' hφ01' (hKL.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨q,hq,hqm,?_,?_,?_,?_⟩
  · refine hqE.trans ((add_le_add_left hE₀ _).trans ?_)
    rw [ENNReal.ofReal_add (by positivity : 0 ≤ b^2*(ε+δ)+εR) hη.le,
      ENNReal.ofReal_add (by positivity : 0 ≤ b^2*(ε+δ)) hεR]
  · intro hp
    exact hqObs.trans (add_le_add_left (add_le_add_left (hNobs hp) _) _)
  · intro j hj hjN
    have hBlock' : klDiv (margLE j hjN P) (prodLaw g j) ≤ ENNReal.ofReal ε := by
      dsimp only [P]
      rw [hgDef,klDiv_margLE_scale_two ha.ne' hb.ne' hfp hfm hjN]
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hjN
      rw [margLE_add_eq_marg]
      exact hBlock j hj n
    have hle : (j:ℝ)*γ*Real.log (1/γ) ≤ (k:ℝ)*γ*Real.log (1/γ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hγ.le) hlog
    refine (hqB j hjN).trans ?_
    rw [ENNReal.ofReal_add (by positivity : 0 ≤ ε+(k:ℝ)*γ*Real.log (1/γ)) hη.le,
      ENNReal.ofReal_add hε.le (by positivity : 0 ≤ (k:ℝ)*γ*Real.log (1/γ))]
    exact add_le_add_left (add_le_add hBlock' (ENNReal.ofReal_le_ofReal hle)) _
  · have hN0 : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hNC : 0 ≤ (N:ℝ) * Real.log (C:ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hC)
    refine (hqFull.trans (add_le_add_left (add_le_add_left hKL _) _)).trans ?_
    rw [← ENNReal.ofReal_add hNC (by positivity),← ENNReal.ofReal_add (by positivity) hη.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sub_nonneg.mpr hN0) hη.le])
end KineticRiesz.Impl.LaneH.SlowUltra
