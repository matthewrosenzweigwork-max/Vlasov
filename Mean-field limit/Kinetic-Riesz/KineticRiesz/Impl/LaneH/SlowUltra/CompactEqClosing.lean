module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactControlledSetup
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactSchedule
public import KineticRiesz.Impl.LaneH.SlowUltra.JointMollified
public import KineticRiesz.Impl.LaneH.SlowUltra.ShiftDynamics
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveClosing

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology ProbabilityTheory InformationTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG.Scaling KineticRiesz.LaneF
open KineticRiesz.LaneG (IsCcProbDensity densLaw)
open scoped ENNReal ContDiff NNReal
variable {d : ℕ}

/-- Restore and smooth the same joint law, preserving the exact first marginal and
using the already bounded errors in the four observables. -/
private theorem finish_eq_column {s b θ Δ η γ ε H C' : ℝ}
    (hd : 2 ≤ d) (hs : 0 < s) {g : Phase d → ℝ}
    (hgcc : IsCcProbDensity g) (hgf : VlasovEnergyFinite s g)
    {N k : ℕ} (hN : 0 < N) (hkN : k ≤ N) (R : Measure (Config d N))
    [IsProbabilityMeasure R] (hRS : IsSymmetric R) {cap : ℝ≥0∞}
    (hcap : cap ≠ ⊤) (hcap0 : cap ≠ 0) (hRd : R ≤ cap • prodLaw g N)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hη : 0 < η) (hε : 0 < ε)
    (hD : (ENNReal.ofReal (1-γ) • R).map (fun Z => Z ⟨0,hN⟩) ≤ densMeas g)
    {φ' : Pos d → ℝ} (hφ' : Continuous φ') (hφ'B : ∀ z, 0 ≤ φ' z ∧ φ' z ≤ 1)
    (hC' : 0 ≤ C') (hθ : 0 < θ)
    (hRKL : klDiv R (prodLaw g N) ≤ ENNReal.ofReal ((N:ℝ)*C'))
    (hRk : klDiv (margLE k hkN R) (prodLaw g k) ≤ ENNReal.ofReal (3*ε))
    (hRenergy : (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂R) ≤
      ENNReal.ofReal (b^2*(4*ε)))
    (hRobs : (∫ Z, φ' (phaseAtOne s Z ⟨0,hN⟩).1 ∂R) ≤ 1/2+H*ε+ε)
    (hErest : (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g|
      ∂restoreQ hN g (ENNReal.ofReal (1-γ) • R) γ) ≤
      ENNReal.ofReal (1-γ) * (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂R) +
        ENNReal.ofReal η)
    (hγKl : (k:ℝ)*γ*Real.log (1/γ) < θ/8)
    (hγΔ : γ < Δ/8) (hηθ : η ≤ θ/8) (hηΔ : η ≤ Δ/8)
    (hεθ : ε*(16*(b^2+1)) ≤ θ) (hεΔ : ε*(16*(H+1)) ≤ Δ) :
    ∃ q : Config d N → ℝ, IsSmoothSymCompactLaw q ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas g) ∧
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂densLaw q) ≤ ENNReal.ofReal θ ∧
      (∀ hN : 0 < N, (∫ Z, φ' (phaseAtOne s Z ⟨0,hN⟩).1 ∂densLaw q) ≤ 1/2+Δ) ∧
      (∀ j ≤ k, ∀ hj : j ≤ N, klDiv (margLE j hj (densLaw q)) (prodLaw g j) ≤ ENNReal.ofReal θ) ∧
      klDiv (densLaw q) (prodLaw g N) ≤ ENNReal.ofReal ((N:ℝ)*(C'+γ*Real.log (1/γ)+η)) := by
  have hRF : klDiv R (prodLaw g N) ≠ ⊤ := (hRKL.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨q,hq,hqM,hqE,hqO,hqK,hqF⟩ := restore_compact_stage hd hs hgcc hgf hN R hRS
    hcap hcap0 hRd hγ hγ₁ hη hD hφ' hφ'B hRF
  have hγLog : 0 ≤ Real.log (1/γ) := Real.log_nonneg ((one_le_div hγ).mpr hγ₁.le)
  refine ⟨q,hq,hqM,?_,?_,?_,?_⟩
  · refine hqE.trans ((add_le_add_left hErest _).trans ?_)
    have hCoef : ENNReal.ofReal (1-γ) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
    have h' := (mul_le_of_le_one_left' (a:= (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂R)) hCoef).trans hRenergy
    refine (add_le_add_left (add_le_add_left h' _) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ b^2*(4*ε)) hη.le,
      ← ENNReal.ofReal_add (by positivity : 0 ≤ b^2*(4*ε)+η) hη.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sq_nonneg b) hε.le])
  · intro _hpos
    change (∫ Z, φ' (phaseAtOne s Z ⟨0,hN⟩).1 ∂densLaw q) ≤ 1/2+Δ
    have hΔ : 0 < Δ := by linarith only [hγ,hγΔ]
    exact hqO.trans (by linarith only [hRobs,hεΔ,hηΔ,hγΔ,hΔ])
  · intro j hj hjN
    have hRPr : IsProbabilityMeasure (margLE k hkN R) := by unfold margLE; infer_instance
    have hM := margLE_klDiv_le_prod (isProbDensity_of_isCcProbDensity hgcc) (margLE k hkN R) j hj
    rw [margLE_margLE_exact] at hM
    have h' := hM.trans hRk
    have hj' : (j:ℝ)*γ*Real.log (1/γ) ≤ θ/8 := by
      have hc : (j:ℝ) ≤ k := by exact_mod_cast hj
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hγ.le) hγLog).trans hγKl.le
    refine (hqK j hjN).trans ((add_le_add_left (add_le_add h' (ENNReal.ofReal_le_ofReal hj')) _).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 3*ε) (by positivity : 0 ≤ θ/8),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ 3*ε+θ/8) hη.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    refine hqF.trans ((add_le_add_left (add_le_add_left hRKL _) _).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (N:ℝ)*C') (by positivity : 0 ≤ (N:ℝ)*γ*Real.log (1/γ)),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ (N:ℝ)*C'+(N:ℝ)*γ*Real.log (1/γ)) hη.le]
    apply ENNReal.ofReal_le_ofReal

    nlinarith [mul_le_mul_of_nonneg_right hN' hη.le]

private theorem finite_time_loss_bound {F E ε h : ℝ} (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hε : ε ≤ 1) (hh : 0 ≤ h) (hhe : h ≤ ε) :
    F*h*(1+2*(E+2*ε+ε)) ≤ (F*(1+2*(E+3)))*ε := by
  rw [mul_right_comm F h,mul_assoc F,mul_assoc F]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hhe hh (by positivity)) hF

private theorem shifted_scaled_observation {s T a r K ε : ℝ} {N : ℕ}
    (hs : 0 < s) (hsd : s < d) (hT : 0 < T) (ha : 0 < a) (hr : T^2*a^(s+2) = 1)
    (hrp : 0 ≤ r) (Q : Measure (Config d N)) [IsProbabilityMeasure Q]
    (ν : Measure (Phase d)) [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, ‖u‖ ≤ r)
    (hQNC : ∀ᵐ Z ∂Q, NoCollision Z)
    (hRNC : ∀ᵐ Z ∂(sharedShiftLaw Q ν).map (scaleMap a (a*T)), NoCollision Z)
    {φ : Pos d → ℝ} {L : ℝ≥0} (hF : LipschitzWith L φ)
    (hφ01 : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1) (i : Fin N)
    (hQobs : (∫ Z, φ ((particlePath (odeField s 1) T Z ⟨T,hT.le,le_rfl⟩) i).1 ∂Q) ≤ K)
    (hδr : (L:ℝ)*(1+T)*r ≤ ε) :
    (∫ Z, φ (a⁻¹ • (phaseAtOne s Z i).1) ∂(sharedShiftLaw Q ν).map (scaleMap a (a*T))) ≤ K+ε := by
  let φ' : Pos d → ℝ := fun x => φ (a⁻¹ • x)
  let S := sharedShiftLaw Q ν
  let R := S.map (scaleMap a (a*T))
  have hEq : (∫ Z, φ' (phaseAtOne s Z i).1 ∂R) = ∫ Z, c9Test s φ' i Z ∂R :=
    integral_congr_ae (hRNC.mono fun Z hz => (c9Test_eq _ _ hz).symm)
  change (∫ Z, φ' (phaseAtOne s Z i).1 ∂R) ≤ K+ε
  rw [hEq,unit_time_observable_map hs hT ha hr hF.continuous i S (sharedShiftLaw_noCollision hQNC ν)]
  exact (sharedShiftLaw_terminal_test hs hsd hT.le hrp Q ν hν hQNC hF hφ01 i).trans
    (add_le_add hQobs hδr)

/-- One complete compact column in the exact-marginal range. The same
conditioned cloud supplies the first marginal, every entropy, the particle
energy and the true terminal-time mismatch. -/
theorem PreparedCompactControlled.smooth_eq_column {hd : 2 ≤ d} {s : ℝ}
    (P : PreparedCompactControlled d hd s) (hMain : ThmMainAt d) (hs : 0 < s) (hrange : EqRange d s)
    {a : ℝ} (ha : 0 < a) (hr : P.T^2*a^(s+2) = 1)
    (k : ℕ) (hk : 0 < k) {θ Δ : ℝ} (hθ : 0 < θ) (hΔ : 0 < Δ) :
    let g := pushDens (phaseScale d ha.ne' (mul_pos ha P.hT).ne') P.f
    let φ' : Pos d → ℝ := fun x => P.φ (a⁻¹ • x)
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∃ q : Config d N → ℝ,
      IsSmoothSymCompactLaw q ∧
      (∀ i, (densLaw q).map (fun Z => Z i) = densMeas g) ∧
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂densLaw q) ≤ ENNReal.ofReal θ ∧
      (∀ hN : 0 < N, (∫ Z, φ' (phaseAtOne s Z ⟨0,hN⟩).1 ∂densLaw q) ≤ 1/2+Δ) ∧
      (∀ j ≤ k, ∀ hj : j ≤ N, klDiv (margLE j hj (densLaw q)) (prodLaw g j) ≤ ENNReal.ofReal θ) ∧
      klDiv (densLaw q) (prodLaw g N) ≤ ENNReal.ofReal ((N:ℝ)*C) := by
  intro g φ'
  have hsd : s < d := by linarith [eqRange_subcritical hrange]
  let b := a*P.T
  have hb : 0 < b := mul_pos ha P.hT
  let D := phaseScale d ha.ne' hb.ne'
  have hgDef : g = pushDens D P.f := rfl
  have hfm := P.hfC.continuous.measurable
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  have hfcc : IsCcProbDensity P.f := ⟨P.hfC,P.hfK,P.hf.1,P.hf.2.2⟩
  have hgcc : IsCcProbDensity g := isCcProbDensity_pushDens D hfcc
  have hg := isProbDensity_of_isCcProbDensity hgcc
  have hgc := hgcc.1.continuous
  have hφ' : Continuous φ' := P.hφs.continuous.comp (continuous_const_smul _)
  have hφ'B (z : Pos d) : 0 ≤ φ' z ∧ φ' z ≤ 1 := P.hφ01 _
  have hφPair (x : Pos d) : P.φ x + P.φ (swapFirstTwo hd x) ≤ 1 := by
    rw [P.hφ]
    dsimp only
    rw [P.hodd]
    linarith [P.hχ1 x,P.hχ1 (swapFirstTwo hd x)]
  obtain ⟨F,hF⟩ := P.hφs.lipschitzWith_of_hasCompactSupport P.hφK (by simp)
  obtain ⟨Mρ,hMρ,hρ⟩ := spatialDensityL_bdd_of_cc hgc hgcc.2.1
  let η := min (θ/8) (Δ/8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηθ : η ≤ θ/8 := min_le_left _ _
  have hηΔ : η ≤ Δ/8 := min_le_right _ _
  obtain ⟨γ₀,hγ₀,hRestore⟩ := restore_energy (Or.inl ⟨hs,hsd⟩) hg hMρ (ae_of_all _ hρ)
    (kineticPart_ne_top_of_cc hgc hgcc.2.1) (logMoment_ne_top_of_cc hgc hgcc.2.1 hg.1)
    (vlasovEnergy s g) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨γ,hγ,hγBound,hγKl⟩ := choose_small_mix k
    (show 0 < min γ₀ (min 1 (Δ/8)) from lt_min hγ₀ (lt_min zero_lt_one (by positivity)))
    (show 0 < θ/8 by positivity)
  have hγ₀' : γ < γ₀ := hγBound.trans_le (min_le_left _ _)
  have hγ₁ : γ < 1 := hγBound.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hγΔ : γ < Δ/8 := hγBound.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let E := vlasovEnergy s P.f
  have hE : 0 ≤ E := positive_vlasovEnergy_nonneg hs P.f
  let H := (F:ℝ)*(1+2*(E+3))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let ε := min (γ/4) (min (θ/(16*(b^2+1))) (Δ/(16*(H+1))))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεγ : ε ≤ γ/4 := min_le_left _ _
  have hε1 : ε ≤ 1 := by linarith
  have hεθ : ε*(16*(b^2+1)) ≤ θ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hεΔ : ε*(16*(H+1)) ≤ Δ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A,hA⟩ := P.stages k ε hε
  have hKpos (z : Phase d) (hz : z ∈ A.K) : 0 < P.f z := A.hKp hz
  obtain ⟨V₀,hV₀⟩ := A.hK.isBounded.exists_norm_le
  let V := max V₀ 0
  have hV : 0 ≤ V := le_max_right _ _
  have hVK (z : Phase d) (hz : z ∈ A.K) : ‖z.2‖ ≤ V :=
    (norm_snd_le _).trans ((hV₀ z hz).trans (le_max_left _ _))
  let α := ε/((k:ℝ)+1)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαε : α ≤ ε := div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let ρ := min 1 (min (ε/(V+1)) (ε/(((F:ℝ)+1)*(1+P.T))))
  have hDenF : 0 < ((F:ℝ)+1)*(1+P.T) :=
    mul_pos (by linarith [F.coe_nonneg]) (by linarith [P.hT])
  have hρ : 0 < ρ := lt_min zero_lt_one (lt_min (by positivity) (div_pos hε hDenF))
  obtain ⟨r,m,hrp,hrρ,hm,hKm,hRef⟩ := shift_geometry P.hfC.continuous P.hfK A.hK hKpos hα hρ
  obtain ⟨β,hβ,hβCut,M,L,hM,hL⟩ := shift_density_exists (d:=d) hrp
  let ν := densMeas β
  have hνP : IsProbabilityMeasure ν := LaneE.densMeas_isProbabilityMeasure (isProbDensity_of_isCcProbDensity hβ)
  have hν := shift_density_ball_ae hβ.1.continuous.measurable hβCut
  have hηr : V*r+r^2/2 ≤ ε := by
    have hOne := hrρ.trans (min_le_left _ _)
    have hBound := (le_div_iff₀ (by positivity : 0 < V+1)).1
      (hrρ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith [mul_le_mul_of_nonneg_right hOne hrp.le]
  have hδr : (F:ℝ)*(1+P.T)*r ≤ ε := by
    have hBound := (le_div_iff₀ hDenF).1
      (hrρ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [mul_nonneg hrp.le P.hT.le]
  have hLog : 0 ≤ Real.log (1+α) := Real.log_nonneg (by linarith)
  have hLogK : (k:ℝ)*Real.log (1+α) ≤ ε := by
    have h1 : Real.log (1+α) ≤ α := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+α)]
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans (by
      dsimp [α]; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith)
  have hY := A.shifted_first_dom hε1 hMain hs hrange P.hGC P.hGK P.hG P.hf hfm
    (isProbDensity_of_isCcProbDensity hβ) hβ.1.continuous hM hL hm hα.le hαε hβCut hRef hKm
  obtain ⟨C,hC,hFull,hBlock⟩ := A.conditioned_stage_entropy hA hk hMain hs hrange
    P.hGC P.hGK P.hG P.hf P.hfC.continuous
  obtain ⟨U,hU,hVol⟩ := A.jointLaw_dom_volume hA hs hsd P.hGC P.hGK P.hG P.hf
  obtain ⟨hgf,hgE⟩ := unit_time_energy hs P.hT ha hr P.hf hfm A.hEf
  change vlasovEnergy s g = b^2*E at hgE
  have hDyn := A.joint_particle_observation hMain hs hrange hε.le P.hGC P.hGK P.hG P.hT.le hε
    P.hφ01 hφPair hF
  have hSur := A.jointEvent_probability_tendsto hMain hs hrange P.hGC P.hGK P.hG
  let C' := C+Real.log (1+α)
  let C'' := C'+γ*Real.log (1/γ)+η
  refine ⟨C'',?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop k,hY,hFull,hBlock ε hε,hDyn,
    hSur.eventually (eventually_gt_nhds (show (2:ℝ≥0∞)⁻¹ < 1 by norm_num))]
    with N hN hkN hY' hFull' hBlock' hDyn' hSurN
  have hSur0 := (lt_trans (by norm_num : (0:ℝ≥0∞) < (2:ℝ≥0∞)⁻¹) hSurN).ne'
  let Q := A.particleJointLaw N
  let S := sharedShiftLaw Q ν
  let R := S.map (scaleMap a b)
  let i : Fin N := ⟨0,hN⟩
  obtain ⟨hQP,hQS⟩ := A.jointLaw_prob_sym hs hsd P.hGC P.hG P.hf N hSur0
  obtain ⟨hSP,hSS⟩ := sharedShiftLaw_prob_sym Q hQS ν
  have hRP : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scaleMap _ _).aemeasurable).2 hSP
  have hRS : IsSymmetric R := isSymmetric_map_scaleMap hSS
  have hPK := A.jointLaw_endpoint_support hs hsd N
  have hSK := sharedShiftLaw_everyLabel Q ν A.hK hPK hν
  have hVcap : ∀ᵐ Z ∂Q, ∀ j : Fin N, ‖(Z j).2‖ ≤ V := hPK.mono (fun _ hZ j => hVK _ (hZ j))
  have hSV := sharedShiftLaw_dom_volume Q ν (hVol N hSurN.le)
  have hKC := (shiftEnvelope_compact A.hK r).isClosed.measurableSet
  have hSC := prodLaw_ref_pos_dom_of_volume_dom P.hf hfm hm hKC hKm hSV hSK
  let cap := ENNReal.ofReal (2*U^N)*(ENNReal.ofReal (m^N))⁻¹
  have hcap0 : cap ≠ 0 := mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.2 (by positivity)))
    (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
  have hcap : cap ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 (ne_of_gt (ENNReal.ofReal_pos.2 (pow_pos hm _))))
  have hRd : R ≤ cap • prodLaw g N := prodLaw_map_dom_scale_two ha.ne' hb.ne' hfm hSC
  have hD : (ENNReal.ofReal (1-γ) • R).map (fun Z => Z i) ≤ densMeas g := by
    have hD' := eval_map_dom_scale_two ha.ne' hb.ne' hfm i (hY' hN)
    rw [Measure.map_smul _ (measurable_pi_apply i).aemeasurable]
    intro B
    have h := mul_le_mul_right (hD' B) (ENNReal.ofReal (1-γ))
    simp only [Measure.smul_apply,smul_eq_mul] at h ⊢
    refine h.trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (sub_nonneg.mpr hγ₁.le)]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by nlinarith [mul_nonneg hγ.le hε.le]))
  have hQRef := LaneE.prodLaw_isProbabilityMeasure P.hf N
  have hRRef := LaneE.prodLaw_isProbabilityMeasure hg N
  have hRKL : klDiv R (prodLaw g N) ≤ ENNReal.ofReal ((N:ℝ)*C') := by
    rw [hgDef,← prodLaw_map_scaleMap hfm N ha.ne' hb.ne',klDiv_map_scaleMap ha.ne' hb.ne']
    refine (sharedShiftLaw_kl_upper P.hf hfm A.hK.isClosed.measurableSet
      (by linarith : 1 ≤ 1+α) Q hPK ν (hν.mono fun u hu z hz => hRef z hz u hu)).trans ?_
    rw [mul_add,ENNReal.ofReal_add (by positivity : 0 ≤ (N:ℝ)*C) (by positivity : 0 ≤ (N:ℝ)*Real.log (1+α))]
    exact add_le_add_left hFull' _
  have hRk : klDiv (margLE k hkN R) (prodLaw g k) ≤ ENNReal.ofReal (3*ε) := by
    rw [hgDef,klDiv_margLE_scale_two ha.ne' hb.ne' P.hf hfm hkN]
    refine (sharedShiftLaw_marg_kl_upper P.hf hfm A.hK.isClosed.measurableSet (by linarith : 1 ≤ 1+α)
      hkN Q hPK ν (hν.mono fun u hu z hz => hRef z hz u hu)).trans ?_
    refine (add_le_add (hBlock' hkN) (ENNReal.ofReal_le_ofReal hLogK)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε+ε) hε.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hRenergy : (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s g| ∂R) ≤
      ENNReal.ofReal (b^2*(4*ε)) := by
    dsimp only [R]
    rw [hgE,unit_time_energy_error_map hs P.hT ha hr,ENNReal.ofReal_mul (sq_nonneg _)]
    refine mul_le_mul_right ((sharedShiftLaw_energy_upper hrp.le hV (by positivity : 0 ≤ 2*ε+ε)
      Q ν hν hVcap hDyn'.1).trans (ENNReal.ofReal_le_ofReal (by linarith))) _
  have hRNC := le_prodLaw_noCollision (by omega : 1 ≤ d) hg hgc.measurable hRd
  have hQNC : ∀ᵐ Z ∂Q, NoCollision Z :=
    (klDiv_ne_top_iff.1 (hFull'.trans_lt ENNReal.ofReal_lt_top).ne).1.ae_le
      (ae_iff.2 (prodLaw_noCollision_measure_zero (by omega : 1 ≤ d) P.hf hfm N))
  have hAux : (F:ℝ)*A.h*(1+2*(E+2*ε+ε)) ≤ H*ε :=
    finite_time_loss_bound F.coe_nonneg hE hε1 A.hpos.le A.hsmall.le
  have hQobs : (∫ Z, P.φ ((particlePath (odeField s 1) P.T Z ⟨P.T,P.hT.le,le_rfl⟩) i).1 ∂Q) ≤
      1/2 + H*ε := (hDyn'.2 i).trans (add_le_add_right hAux _)
  have hRobs : (∫ Z, φ' (phaseAtOne s Z i).1 ∂R) ≤ 1/2 + H*ε + ε :=
    shifted_scaled_observation hs hsd P.hT ha hr hrp.le Q ν hν hQNC hRNC hF P.hφ01 i hQobs hδr
  exact finish_eq_column hd hs hgcc hgf hN hkN R hRS hcap hcap0 hRd hγ hγ₁ hη hε hD hφ' hφ'B
    (add_nonneg hC hLog) hθ hRKL hRk hRenergy hRobs (hRestore γ hγ hγ₀' hγ₁ N hN R hD)
    hγKl hγΔ hηθ hηΔ hεθ hεΔ

end KineticRiesz.Impl.LaneH.SlowUltra
