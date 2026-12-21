module
public import KineticRiesz.Pro.CovPlaneScattering
public import KineticRiesz.Pro.CovPlaneEvolution
public import KineticRiesz.LaneG.FailureCentralPair
public import KineticRiesz.LaneG.FailureTimeI5

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneG.FailEnt (grpSize_two smulFst measurable_smulFst measurable_castCfg)
open KineticRiesz.Impl.LaneD.PairCentralSpec KineticRiesz.Impl.LaneD.PairScale KineticRiesz.Impl.LaneD.PairLaw
open MeasureTheory Filter Set Metric Topology ProbabilityTheory
open scoped ENNReal
variable {d : ℕ}

@[expose] def internalLawIso (S : Pos d ≃ₗᵢ[ℝ] Pos d) (hd : 2 ≤ d) (δ : FailData d)
    (s lam : ℝ) (N : ℕ) : Measure (Config d (grpSize d)) :=
  (pairParamLawIso S δ.π δ.ϑ δ.g).map fun q =>
    castCfg (grpSize_two hd).symm (pairCentral s lam N q)

@[expose] def centralIso (S : Pos d ≃ₗᵢ[ℝ] Pos d) (hd : 2 ≤ d) (δ : FailData d)
    (s lam : ℝ) (j n : ℕ) : Measure (Config d (grpSize d * n)) :=
  centralLaw (cpLaw δ j) (internalLawIso S hd δ s lam (grpSize d * n))
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)

@[expose] def planeLaunch (hd : 4 ≤ d) (δ : FailData d) (s : ℝ) (j : ℕ) (lam : ℝ)
    (n : ℕ) : Measure (Config d (grpSize d * n)) :=
  let h := stepH δ.H (grpSize d * n)
  eqTwoLaw (planeS d) (centralIso (planeS d) (by omega) δ s lam j n)
    (exactFlowAt (odeField s lam) (-h) h (-h)) (exactFlowAt (odeField s lam) (-h) h h)

section
variable (S : Pos d ≃ₗᵢ[ℝ] Pos d)

theorem isProbabilityMeasure_internalLawIso (hd : 2 ≤ d) (δ : FailData d)
    (s : ℝ) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) (_hN : 1 ≤ N)
    (hπ0 : ∀ x, 0 ≤ δ.π x) (hπ1 : ∫ x, δ.π x = 1)
    (hϑ0 : ∀ x, 0 ≤ δ.ϑ x) (hϑ1 : ∫ x, δ.ϑ x = 1)
    (hg0 : ∀ x, 0 ≤ δ.g x) (hg1 : ∫ x, δ.g x ∂((volume : Measure (Pos d)).toSphere) = 1)
    (hs : 0 ≤ s) (hπs : Continuous δ.π) (hπI : tsupport δ.π ⊆ Ioi 0)
    {ε : ℝ} {U : Set (Pos d)} {Gr : Set (Pos d ≃ₗᵢ[ℝ] Pos d)}
    (hcap : IsSec5CapData S δ.g ε U Gr) :
    IsProbabilityMeasure (internalLawIso S hd δ s lam N) := by
  clear hlam hs hπs hπI hcap
  have := isProbabilityMeasure_pairParamLawIso S δ.π δ.ϑ δ.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  rw [internalLawIso]
  infer_instance

theorem ae_pairParamLawIso_fst_le {π ϑ : ℝ → ℝ} {g : Pos d → ℝ} (hπm : Measurable π) {Pm : ℝ}
    (hPm : ∀ x, π x ≠ 0 → x ≤ Pm) : ∀ᵐ q ∂(pairParamLawIso S π ϑ g), q.1 ≤ Pm := by
  have h1 : ∀ᵐ x ∂((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (π x)), x ≤ Pm := by
    rw [ae_withDensity_iff hπm.ennreal_ofReal]
    refine ae_of_all _ fun x hx => hPm x fun h => hx (by rw [h, ENNReal.ofReal_zero])
  unfold pairParamLawIso
  exact (Measure.quasiMeasurePreserving_fst).ae h1

/-- Fv5c pairs core (UNCONDITIONAL): from the a.e. pair-orbit spec at one `N` and a compactly
supported density `ρ₀` of the scaled central phase at that `N`, the internal law is carried by
`pairSet` (positions `≤ N^{-1/s} R`, velocities `≤ R`, scaled pair potential `≤ 2 P²`). -/
theorem ae_internalLaw_pair_core_iso (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hlam : 0 < lam) {ρ₀ : Phase d → ℝ} (hρm : Measurable ρ₀) {R : ℝ}
    (hR : ∀ z, ρ₀ z ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R) (hπm : Measurable δ.π) {Pm : ℝ}
    (hPm : ∀ x, δ.π x ≠ 0 → x ≤ Pm) {N : ℕ} (hN : 1 ≤ N)
    (hspec : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧
        k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q)
    (hψ : (pairParamLawIso S δ.π δ.ϑ δ.g).map
        (fun q => (((N : ℝ) ^ (1 / s)) • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z)) :
    ∀ᵐ X ∂(internalLawIso S hd δ s lam N),
      X ∈ pairSet s (lam / N) ((N : ℝ) ^ (1 / s))⁻¹ R (2 * Pm ^ 2) := by
  have hm := grpSize_two hd
  set L : ℝ := (N : ℝ) ^ (1 / s) with hLdef
  have hN0 : 0 < N := hN
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _
  have hc : 0 < lam / N := div_pos hlam (Nat.cast_pos.2 hN)
  set P := pairParamLawIso S δ.π δ.ϑ δ.g with hPdef
  -- AEMeasurability of the rescaled central phase (else its law would be a Dirac); as in F's
  -- staged `internalGrp_le_core` (Impl.LaneG.FailEntLowerPair)
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have : NullSingletonClass (volume : Measure (Pos d)) := inferInstance
  have : NullSingletonClass (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hψm : AEMeasurable (fun q => (L • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) P := by
    by_contra hne
    by_cases hP : P = 0
    · exact hne (hP ▸ aemeasurable_zero_measure)
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hne hP] at hψ
      have h1 := congrArg (fun μ : Measure (Phase d) => μ {Classical.ofNonempty}) hψ
      rw [Measure.dirac_apply_of_mem (mem_singleton _),
        withDensity_absolutelyContinuous _ _ (measure_singleton _)] at h1
      exact one_ne_zero h1
  have hX0m : AEMeasurable (fun q => pairCentral s lam N q 0) P :=
    ((measurable_smulFst L⁻¹).comp_aemeasurable hψm).congr (ae_of_all _ fun q => by
      simp [smulFst, smul_smul, inv_mul_cancel₀ hL.ne'])
  have hanti : ∀ᵐ q ∂P, pairCentral s lam N q 1 = -pairCentral s lam N q 0 := by
    filter_upwards [hspec] with q hq
    obtain ⟨k, -, -, -, -, -, w, hw, hw0⟩ := hq
    obtain ⟨a1, a2⟩ := pair_antisymm hw 0
    rw [hw0] at a1 a2
    exact Prod.ext a1 a2
  have hpcm : AEMeasurable (pairCentral s lam N) P := by
    refine AEMeasurable.congr (f := fun q => ![pairCentral s lam N q 0, -pairCentral s lam N q 0])
      (AEMeasurable.of_eval fun i => ?_) ?_
    · fin_cases i
      · exact hX0m
      · exact hX0m.neg
    · filter_upwards [hanti] with q hq
      funext i
      fin_cases i <;> simp [hq]
  have hφm : AEMeasurable (fun q => castCfg hm.symm (pairCentral s lam N q)) P :=
    (measurable_castCfg _).comp_aemeasurable hpcm
  have hint : internalLawIso S hd δ s lam N = P.map fun q => castCfg hm.symm (pairCentral s lam N q) := by
    simp only [internalLawIso, hPdef]
  -- the scaled central phase lies in the support of `ρ₀`
  have hb : ∀ᵐ q ∂P, ‖L • (pairCentral s lam N q 0).1‖ ≤ R ∧ ‖(pairCentral s lam N q 0).2‖ ≤ R := by
    have hz : ∀ᵐ z ∂((volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z)),
        ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
      rw [ae_withDensity_iff hρm.ennreal_ofReal]
      exact ae_of_all _ fun z hz => hR z fun h => hz (by rw [h, ENNReal.ofReal_zero])
    have hS : MeasurableSet {z : Phase d | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} :=
      (measurableSet_le (f := fun z : Phase d => ‖z.1‖) (by fun_prop) measurable_const).inter
        (measurableSet_le (f := fun z : Phase d => ‖z.2‖) (by fun_prop) measurable_const)
    rw [← hψ, ae_map_iff (p := fun z : Phase d => ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R) hψm hS] at hz
    exact hz
  have hπ := ae_pairParamLawIso_fst_le S (ϑ := δ.ϑ) (g := δ.g) hπm hPm
  rw [hint, ae_map_iff (p := fun X => X ∈ pairSet s (lam / N) L⁻¹ R (2 * Pm ^ 2)) hφm
    (measurableSet_pairSet hs _ _ _ _)]
  filter_upwards [hspec, hb, hπ] with q hq hbq hq1
  obtain ⟨k, hk, hk1, -, -, -, w, hw, hw0⟩ := hq
  obtain ⟨a1, a2⟩ := pair_antisymm hw 0
  rw [hw0] at a1 a2
  have hE : groupEnergy s (lam / N) (pairCentral s lam N q) = k.1 ^ 2 := by
    rw [← hw0]; exact isPairOrbit_groupEnergy hs hlam hN0 hk hw 0
  have hk0 : 0 < k.1 := hk.1
  have hkP : k.1 ^ 2 ≤ Pm ^ 2 := by
    rw [hk1] at hk0 ⊢
    exact pow_le_pow_left₀ hk0.le hq1 2
  have hpos0 : ‖(pairCentral s lam N q 0).1‖ ≤ L⁻¹ * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL] at hbq
    rw [le_inv_mul_iff₀ hL]
    exact hbq.1
  have hnorm : ∀ a : Fin 2, ‖(pairCentral s lam N q a).1‖ = ‖(pairCentral s lam N q 0).1‖ ∧
      ‖(pairCentral s lam N q a).2‖ = ‖(pairCentral s lam N q 0).2‖ := by
    intro a
    fin_cases a
    · exact ⟨rfl, rfl⟩
    · simp only [Fin.mk_one, Fin.isValue]
      rw [a1, a2, norm_neg, norm_neg]
      exact ⟨rfl, rfl⟩
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · simp only [castCfg]
    rw [(hnorm _).1, (hnorm _).2]
    exact ⟨hpos0, hbq.2⟩
  · simp only [castCfg]
    have hab' : Fin.cast hm a ≠ Fin.cast hm b := fun h => hab (Fin.cast_injective _ h)
    have hnc := hw.1.1 0 _ _ hab'
    rw [hw0] at hnc
    refine ⟨hnc, ?_⟩
    have h1 := (energy_bounds hs hc (pairCentral s lam N q)).2 _ _ hab'
    rw [hE] at h1
    linarith

/- `log x · (x^{-D})^{-s} / x ≤ 2/(1 - D s)` for `x ≥ 1` and `D s < 1`. -/

end

theorem actual_plane_central_support (hd : 4 ≤ d) {s lam : ℝ} (hs : 0 < s ∧ s < d) (hlam : 0 < lam)
    {g : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g kap (planeBand d kap) (bandGroup d))
    (j : ℕ) :
    let δ := data hd s g
    ∃ G : ℕ → ℝ,
      Tendsto (fun n : ℕ => stepH δ.H (grpSize d * n) *
        (Real.sqrt (2 * ((grpSize d * n : ℕ) : ℝ) * G n) / ((grpSize d * n : ℕ) : ℝ))) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᵐ Z ∂(centralLaw (cpLaw δ j) (internalLawIso (planeS d) (by omega) δ s lam (grpSize d * n))
          (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
          (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)),
        NoCollision Z ∧ groupEnergy s (lam / ((grpSize d * n : ℕ) : ℝ)) Z ≤ G n
 := by
  let δ := data hd s g
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨hs, hsd⟩ := hs
  have hbase := isFailData_pairBundle hd₂ (s := s) (Or.inl ⟨hs, hsd⟩)
  have hbase_parts := hbase
  obtain ⟨hρC, hρP, -, -, -, -, -, -, -, -, hpair, -, -, hC₀, hBaseR₀, -, -, hDH, -⟩ := hbase_parts
  obtain ⟨hπs, hπ0, hπ1, hπc, hπI, _, hϑ0, hϑ1, -, -⟩ := hpair hd₂
  have hg0 := hcap.2.2.2.2.1
  have hg1 := hcap.2.2.2.2.2.2.1
  have hspec : ∀ N : ℕ, 1 ≤ N →
      (∀ᵐ q ∂(pairParamLawIso (planeS d) δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧ k.1 = q.1 ∧
        pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q) :=
    pairCentral_spec_ae_iso (planeS d) δ hs.le hlam hπs.continuous hπI hcap
  obtain ⟨ρ₀, hρm, -, hρcs, hρ⟩ := actual_plane_pair_density hd ⟨hs, hsd⟩ hlam hcap
  -- bounds: `R` for the support of `ρ₀`, `Pm` for the support of `π`
  obtain ⟨R₁, hR₁⟩ := hρcs.isCompact.exists_bound_of_continuousOn (continuousOn_id (α := Phase d))
  set R := max R₁ 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : ∀ z, ρ₀ z ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := fun z hz => by
    have h := (hR₁ z (subset_tsupport _ hz)).trans (le_max_left R₁ 0)
    exact ⟨(norm_fst_le z).trans h, (norm_snd_le z).trans h⟩
  obtain ⟨Pm, hPm'⟩ := hπc.isCompact.bddAbove
  have hPm : ∀ x, δ.π x ≠ 0 → x ≤ Pm := fun x hx => hPm' (subset_tsupport _ hx)
  -- scales
  obtain ⟨hD1, hDH', hH1⟩ := hDH hs
  have hdpos : (0 : ℝ) < d := hs.trans hsd
  have hD : 0 < δ.D := lt_trans (by positivity) hD1
  have hDs1 : δ.D < 1 / s := lt_trans hDH' hH1
  have hDs : δ.D * s < 1 := by rw [lt_div_iff₀ hs] at hDs1; linarith
  have hH : 0 < δ.H := hD.trans hDH'
  have hRad : 2 * δ.ρC < δ.R₀ := hBaseR₀
  have hR₀ : 0 < δ.R₀ := (mul_pos (by norm_num : 0 < (2 : ℝ))
    (show 0 < δ.ρC from hρC)).trans hRad
  have hC₀' : 0 < δ.C₀ := hC₀
  have hds : 0 < (d : ℝ) - s := by linarith
  -- constants
  set mm : ℝ := ((grpSize d : ℕ) : ℝ) with hmm
  have hmm0 : 0 ≤ mm := Nat.cast_nonneg _
  set E₀ : ℝ := 2 * Pm ^ 2 with hE₀
  have hE₀0 : 0 ≤ E₀ := by positivity
  set V : ℝ := δ.ρP + R with hV
  set Kc : ℝ := d / (d - s) * δ.C₀ * δ.R₀ ^ ((d : ℝ) - s) + δ.C₀ * (2 / (1 - δ.D * s)) with hKc
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    exact add_nonneg (mul_nonneg (mul_nonneg (div_nonneg hdpos.le hds.le) hC₀'.le)
      (Real.rpow_nonneg hR₀.le _)) (mul_nonneg hC₀'.le
      (div_nonneg (by norm_num) (sub_pos.mpr hDs).le))
  set K : ℝ := V ^ 2 / 2 + (mm * E₀ + mm * 2 ^ s / s * (lam * Kc)) / 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨fun n => ((grpSize d * n : ℕ) : ℝ) * K, ?_, ?_⟩
  · -- the rate `N^{-H} √(2K) → 0`
    have ht := ((tendsto_rpow_neg_atTop hH).comp (tendsto_grpN d)).mul_const (Real.sqrt (2 * K))
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [(tendsto_grpN d).eventually_gt_atTop 0] with n hpos
    simp only [Function.comp, stepH]
    set N : ℝ := ((grpSize d * n : ℕ) : ℝ)
    have : 2 * N * (N * K) = N ^ 2 * (2 * K) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hpos.le, mul_div_cancel_left₀ _ hpos.ne']
  have hBR := ((tendsto_rpow_neg_atTop hD).comp (tendsto_grpN d)).eventually (eventually_le_nhds hR₀)
  filter_upwards [eventually_scale_le hDs1 one_pos (M := R) d, eventually_ge_atTop 1, hBR]
    with n hscale hn1 hBRn
  simp only [Function.comp] at hBRn
  have hm2 : grpSize d = 2 := grpSize_two hd₂
  have hNn : 1 ≤ grpSize d * n := by rw [hm2]; omega
  have hN1 : (1 : ℝ) ≤ ((grpSize d * n : ℕ) : ℝ) := by exact_mod_cast hNn
  set N : ℝ := ((grpSize d * n : ℕ) : ℝ) with hNdef
  have hpos : 0 < N := by linarith
  set c : ℝ := lam / N with hc_def
  have hc : 0 < c := div_pos hlam hpos
  set B : ℝ := sepB δ.D (grpSize d * n) with hBdef
  have hB : 0 < B := Real.rpow_pos_of_pos hpos _
  have hBR' : B ≤ δ.R₀ := hBRn
  set S : ℝ := d / (d - s) * (δ.C₀ * N) * δ.R₀ ^ ((d : ℝ) - s) + δ.C₀ * Real.log N * B ^ (-s)
    with hS
  have hsd' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  have : IsProbabilityMeasure (cpLaw δ j) := by
    have hcp := isProbabilityMeasure_cpLaw hbase j
    exact hcp
  have := isProbabilityMeasure_internalLawIso (planeS d) hd₂ δ _ hlam (grpSize d * n) hNn hπ0 hπ1 hϑ0 hϑ1 hg0 hg1 hs.le hπs.continuous hπI hcap
  -- the internal law is carried by `pairSet`
  have hθ := ae_internalLaw_pair_core_iso (planeS d) δ hd₂ hs hlam hρm hR hπs.continuous.measurable hPm hNn
    (hspec _ hNn) (hρ _ hNn)
  have hκ : ((N : ℝ) ^ (1 / s))⁻¹ * R ≤ 2 * B := by
    have e1 : (1 / N) ^ (1 / s) = (N ^ (1 / s))⁻¹ := by
      rw [one_div N, Real.inv_rpow hpos.le]
    rw [← e1]
    exact hscale
  -- `c S ≤ λ Kc`
  have hcS : c * S ≤ lam * Kc := by
    have h1 := log_mul_rpow_div_le hDs hN1
    have hB' : B = N ^ (-δ.D) := rfl
    have e2 : c * S = lam * (d / (d - s) * δ.C₀ * δ.R₀ ^ ((d : ℝ) - s)) +
        lam * δ.C₀ * (Real.log N * (N ^ (-δ.D)) ^ (-s) / N) := by
      rw [hc_def, hS, hB']
      field_simp
    rw [e2, hKc, mul_add]
    have : lam * δ.C₀ * (Real.log N * (N ^ (-δ.D)) ^ (-s) / N) ≤
        lam * δ.C₀ * (2 / (1 - δ.D * s)) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam.le hC₀.le)
    linarith
  refine ae_centralLaw_of (cpLaw δ j) (internalLawIso (planeS d) hd₂ δ s lam (grpSize d * n))
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun C P => ((∀ i l, i ≠ l → 8 * B < ‖C i - C l‖) ∧ ∀ i, ‖P i‖ ≤ δ.ρP) ∧
      ∀ i, ∑ l ∈ Finset.univ.filter (· ≠ i), ‖C l - C i‖ ^ (-s) ≤ S)
    ?_ ?_ (pairSet s c ((N : ℝ) ^ (1 / s))⁻¹ R E₀) hθ
    (fun X => groupOrbitOf s c X) (fun X => groupOrbitOf_apply_zero s c X) _
    ((isOpen_noCollision d _).measurableSet.inter
      (measurableSet_le (measurable_groupEnergy hs c) measurable_const)) ?_
  · -- measurability of the weakened allowed predicate
    have e3 : {ω : Fin n → (Pos d × Pos d) × Config d (grpSize d) |
        ∀ i, ∑ l ∈ Finset.univ.filter (· ≠ i), ‖(ω l).1.1 - (ω i).1.1‖ ^ (-s) ≤ S} =
        ⋂ i, {ω | ∑ l ∈ Finset.univ.filter (· ≠ i), ‖(ω l).1.1 - (ω i).1.1‖ ^ (-s) ≤ S} := by
      ext ω; simp
    have hm3 : MeasurableSet {ω : Fin n → (Pos d × Pos d) × Config d (grpSize d) |
        ∀ i, ∑ l ∈ Finset.univ.filter (· ≠ i), ‖(ω l).1.1 - (ω i).1.1‖ ^ (-s) ≤ S} := by
      rw [e3]
      exact MeasurableSet.iInter fun i => measurableSet_le (Finset.measurable_sum _ fun l _ => by
        fun_prop) measurable_const
    exact (measurableSet_sepQ (m := grpSize d) B δ.ρP).inter hm3
  · -- allowed centres satisfy the weakening (eq:count)
    intro C P h
    refine ⟨⟨h.2.1, fun i => (h.1 i).2⟩, fun i => ?_⟩
    refine sum_cross_le hs hsd hB hBR' hC₀'.le (grpSize d * n) C h.2.1 (fun i l => ?_) (fun i R hR => ?_) i
    · calc ‖C l - C i‖ ≤ ‖C l‖ + ‖C i‖ := norm_sub_le _ _
        _ ≤ δ.ρC + δ.ρC := add_le_add (h.1 l).1 (h.1 i).1
        _ ≤ δ.R₀ := (by linarith only [hRad])
    · have := h.2.2.1 hs i R hR
      simpa using this
  · -- the deterministic step
    rintro C P X ⟨⟨hsep, hP⟩, hSi⟩ hX
    have hposX : ∀ i a, ‖(X i a).1‖ ≤ 2 * B := fun i a => ((hX i).1 a).1.trans hκ
    have hvel : ∀ i a, ‖P i + (X i a).2‖ ≤ V := fun i a =>
      (norm_add_le _ _).trans (add_le_add (hP i) ((hX i).1 a).2)
    have hin := fun i => (hX i).2
    refine ⟨(central_noCollision_energy hs hc hB hE₀0 C P X hsep hposX hvel hin
      (fun i => groupOrbitOf s c (X i)) (fun i => groupOrbitOf_apply_zero s c (X i))).1, ?_⟩
    refine (central_energy_cross hs hc hB hE₀0 C P X hsep hposX hvel hin hSi
      (fun i => groupOrbitOf s c (X i)) (fun i => groupOrbitOf_apply_zero s c (X i))).trans ?_
    rw [← hmm]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    have : c * mm * (2 ^ s * S / s) = mm * 2 ^ s / s * (c * S) := by ring
    rw [this, hK]
    have : mm * 2 ^ s / s * (c * S) ≤ mm * 2 ^ s / s * (lam * Kc) :=
      mul_le_mul_of_nonneg_left hcS (by positivity)
    linarith



theorem actual_plane_time (hd : 4 ≤ d) {s : ℝ} (hs : 0 < s ∧ s < d)
    {g : Pos d → ℝ} (hcap : IsSec5CapData (planeS d) g kap (planeBand d kap) (bandGroup d)) :
    let δ := data hd s g
    (fun (d m : ℕ) (s : ℝ) (P : ℕ → ℝ → (n : ℕ) → Measure (Config d (m * n))) =>
  ∀ lam : ℝ, 0 < lam → ∀ φ : Pos d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → (∀ x, φ x + φ (planeS d x) ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ᵐ Z ∂(P j lam n), SurvivesUniquelyOn (odeField s lam) 1 Z) ∧
      AEMeasurable (fun Z => particlePath (odeField s lam) 1 Z timeOne) (P j lam n) ∧
      ∀ i : Fin (m * n), ∫ Z, φ ((particlePath (odeField s lam) 1 Z timeOne) i).1 ∂(P j lam n) ≤ 1 / 2 + ε)
      d (grpSize d) s (planeLaunch hd δ s) := by
  let δ := data hd s g
  have hd₂ : 2 ≤ d := by omega
  have hbase := isFailData_pairBundle hd₂ (s := s) (Or.inl hs)
  have hbase_parts := hbase
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hbase_parts
  obtain ⟨hπs, hπ0, hπ1, -, hπI, -, hϑ0, hϑ1, -, -⟩ := hpair hd₂
  have hg0 := hcap.2.2.2.2.1
  have hg1 := hcap.2.2.2.2.2.2.1
  dsimp only
  intro lam hlam φ hφs hφc hφb hφS ε hε j
  have hsd' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl hs
  obtain ⟨G, hrate, hev⟩ := actual_plane_central_support hd hs hlam hcap j
  obtain ⟨L, hL⟩ := hφs.lipschitzWith_of_hasCompactSupport hφc (by simp)
  have hrate' := hrate.const_mul (L : ℝ)
  rw [mul_zero] at hrate'
  have hm : 0 < grpSize d := by rw [grpSize_two hd₂]; norm_num
  filter_upwards [hev, eventually_allowed_ne_zero hsd' hbase j, hrate'.eventually (gt_mem_nhds hε),
    eventually_gt_atTop 0] with n hn hpos hsmall hn0
  have : IsProbabilityMeasure (cpLaw δ j) := by
    have hcp := isProbabilityMeasure_cpLaw hbase j
    exact hcp
  have hNn : 1 ≤ grpSize d * n := Nat.mul_pos hm hn0
  have := isProbabilityMeasure_internalLawIso (planeS d) hd₂ δ _ hlam (grpSize d * n) hNn
    hπ0 hπ1 hϑ0 hϑ1 hg0 hg1 hs.1.le hπs.continuous hπI hcap
  have := isProbabilityMeasure_centralLaw (cpLaw δ j) (internalLawIso (planeS d) hd₂ δ s lam (grpSize d * n))
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (grpSize d * n : ℕ)) X)
    (hpos (internalLawIso (planeS d) hd₂ δ s lam (grpSize d * n)))
  obtain ⟨h1, h2, h3⟩ := time_bound_eqTwoLaw_iso (N := grpSize d * n) (planeS d) hs.1 hsd' hlam
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.mul_pos hm hn0) _ hn hφb hφS hL
  unfold planeLaunch centralIso
  refine ⟨h1, h2, fun i => (h3 i).trans ?_⟩
  unfold stepH at hsmall
  rw [mul_assoc]
  linarith

end KineticRiesz.Pro.CovPlane
