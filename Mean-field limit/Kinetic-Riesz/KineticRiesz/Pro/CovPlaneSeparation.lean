module
public import KineticRiesz.Pro.CovPlanePairKernel
public import KineticRiesz.Impl.LaneC.FailIII.I3DkCore
public import KineticRiesz.Impl.LaneC.FailIII.I3DOfDk

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneD.PairCentralSpec
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal NNReal
variable {d : ℕ}

/-- Distinct blocked pairs have the correct limiting law, after summing over both members. -/
theorem pair_per_g_iso (hd₄ : 4 ≤ d) {s : ℝ} (hss : 0 < s ∧ s < d) {g₀ : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g₀ kap (planeBand d kap) (bandGroup d)) {lam : ℝ} (hlam : 0 < lam) {mm : ℝ≥0} (hmm : 1 < mm) (k j : ℕ) {ε₀ ε₁ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    let δ := data hd₄ s g₀
    let hd : 2 ≤ d := by omega
    ∀ᶠ n : ℕ in atTop, ∀ g : Fin k → Fin n, Function.Injective g → ∀ B : Set (Config d k),
      MeasurableSet B →
      ENNReal.ofReal (1 - ε₀) *
          ∑ a : Fin k → Fin (grpSize d), ((failMixIso (planeS d) hd δ s lam j n).map (pick (secIdx g a))) B ≤
        (ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
            (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k *
          (ENNReal.ofReal (1 + ε₁) ^ k * (mm : ℝ≥0∞))) * (grpSize d : ℝ≥0∞) ^ k *
          prodLaw (failF δ s) k B := by
  classical
  let δ := data hd₄ s g₀
  have hd : 2 ≤ d := by omega
  have hm := grpSize_two hd
  have hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl hss
  let δref := pairBundle d (by omega) s
  have hδ : IsFailData d s δref := isFailData_pairBundle hd hs
  have hδ_parts := hδ
  obtain ⟨-, -, hCs, hPs, hCpos, hC0, hPpos, hP0, -, -, hraw, -⟩ := hδ_parts
  obtain ⟨hπs, hπ0, hπ1, hπcs, hπI, hϑs, hϑ0, hϑ1, hϑcs, -⟩ := hraw hd
  have hg0 := hcap.2.2.2.2.1
  have hg1 := hcap.2.2.2.2.2.2.1
  have hgs := hcap.2.2.2.1.continuous
  have hπpos : ∀ r, δ.π r ≠ 0 → 0 < r := fun r hr =>
    hπI (subset_tsupport _ (Function.mem_support.2 hr))
  have hS : IsSec5Symmetry (planeS d) := isSec5Symmetry_planeS d
  obtain ⟨K, hK, hKdom, hdata⟩ :=
    pair_internal_data_iso (planeS d) δ hd hss.1 hπs.continuous hπcs hπI hϑs.continuous hϑcs hcap
  haveI hparam : IsProbabilityMeasure (pairParamLawIso (planeS d) δ.π δ.ϑ δ.g) :=
    isProbabilityMeasure_pairParamLawIso (planeS d) δ.π δ.ϑ δ.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  haveI hprob : ∀ N, IsProbabilityMeasure (internalLawIso (planeS d) hd δ s lam N) := fun N => by
    rw [internalLawIso]
    infer_instance
  have hθ : ∀ N : ℕ, 1 ≤ N → ∀ᵐ X ∂(internalLawIso (planeS d) hd δ s lam N),
      ∃ k ∈ K, ∃ w, IsPairOrbit s lam N k w ∧ w 0 = castCfg hm X := fun N hN =>
    (hdata lam hlam N hN).1
  have hcc := plane_density_base hd₄ hss hcap
  have hfpd : IsProbDensity (failF δ s) :=
    ⟨hcc.2.2.1, hcc.1.continuous.integrable_of_hasCompactSupport hcc.2.1, hcc.2.2.2⟩
  have hfc := hcc.1.continuous
  have hCnn : ∀ x : Pos d, 0 ≤ δ.rC ‖x‖ := fun x => by
    rcases lt_or_ge ‖x‖ δ.ρC with h | h
    · exact (hCpos x h).le
    · exact (hC0 x h).ge
  have hDens := ofReal_failF_pair_iso (δ := δ) (s := s) hd hPs.continuous hCpos hC0 hPpos hP0
    hπs.continuous hπ0 hπcs hgs hg0
  have hcm : Measurable fun y : Phase d => ENNReal.ofReal (failF δ s y) :=
    ENNReal.measurable_ofReal.comp hfc.measurable
  filter_upwards [failMixIso_map_le_sepOff (planeS d) hd hs (δ := δ) hδ (fun _ => rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl hlam j k hε₀ (α := Config d k),
    branch_pair_minus hm hd hs hδ hlam hK hKdom hmm k j hε₁ (internalLawIso (planeS d) hd δ s lam) hθ,
    branch_pair_plus hm hd hs hδ hlam hK hKdom hmm k j hε₁ (internalLawIso (planeS d) hd δ s lam) hθ,
    eventually_ge_atTop 1] with n hn hm1 hm2 hn1
  intro g hg B hB
  set C₁ : ℝ≥0∞ := ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
            (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k with hC₁
  set C₂ : ℝ≥0∞ := ENNReal.ofReal (1 + ε₁) ^ k * (mm : ℝ≥0∞) with hC₂
  have hC₁t : C₁ ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hC₂t : C₂ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  set N := grpSize d * n with hN
  have hN1 : 1 ≤ N := by
    rw [hN, hm]; omega
  set μ := pairParamLawIso (planeS d) δ.π δ.ϑ δ.g with hμ
  haveI : IsProbabilityMeasure μ := hparam
  obtain ⟨-, hspec, hmeas⟩ := hdata lam hlam N hN1
  set G : ℝ × Pos d × Pos d × ℝ → Config d (grpSize d) :=
    fun q => castCfg hm.symm (pairCentral s lam N q) with hG
  have hint : internalLawIso (planeS d) hd δ s lam N = μ.map G := rfl
  -- the kernels
  set Φm : Fin 2 → (ℝ × Pos d × Pos d × ℝ) → Phase d → ℝ≥0∞ := fun b q y =>
    ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn b • (q.1 • q.2.1)‖) with hΦm
  set Φp : Fin 2 → (ℝ × Pos d × Pos d × ℝ) → Phase d → ℝ≥0∞ := fun b q y =>
    ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn b • (q.1 • planeS d q.2.2.1)‖) with hΦp
  have hmeasE : ∀ b : Fin 2, Measurable fun q : ℝ × Pos d × Pos d × ℝ => pairSgn b • (q.1 • q.2.1) :=
    fun b => by
      have := (measurable_fst.smul (measurable_fst.comp measurable_snd) :
        Measurable fun q : ℝ × Pos d × Pos d × ℝ => q.1 • q.2.1).const_smul (pairSgn b)
      exact this
  have hmeasEp : ∀ b : Fin 2,
      Measurable fun q : ℝ × Pos d × Pos d × ℝ => pairSgn b • (q.1 • planeS d q.2.2.1) :=
    fun b => by
      have := (measurable_fst.smul ((planeS d).continuous.measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))) :
        Measurable fun q : ℝ × Pos d × Pos d × ℝ => q.1 • planeS d q.2.2.1).const_smul (pairSgn b)
      exact this
  have hΦmm : ∀ b, Measurable (Function.uncurry (Φm b)) := fun b =>
    measurable_kernel_uncurry hCs.continuous hPs.continuous _ (hmeasE b)
  have hΦpm : ∀ b, Measurable (Function.uncurry (Φp b)) := fun b =>
    measurable_kernel_uncurry hCs.continuous hPs.continuous _ (hmeasEp b)
  -- θ-level integrands
  set Ξm : Fin 2 → Config d (grpSize d) → Phase d → ℝ≥0∞ := fun b θ y =>
    ENNReal.ofReal (δ.rC ‖y.1‖ * δ.rP ‖y.2 - pairSgn b • ((phaseParam s lam N (castCfg hm θ)).1 •
      pairNMinus s (phaseParam s lam N (castCfg hm θ)))‖) with hΞm
  set Ξp : Fin 2 → Config d (grpSize d) → Phase d → ℝ≥0∞ := fun b θ x =>
    ENNReal.ofReal (δ.rC ‖planeS d x.1‖ * δ.rP ‖planeS d x.2 - pairSgn b • ((phaseParam s lam N (castCfg hm θ)).1 •
      pairNPlus s (phaseParam s lam N (castCfg hm θ)))‖) with hΞp
  have haeM : ∀ᵐ q ∂μ, ∀ b y, Ξm b (G q) y = Φm b q y := by
    filter_upwards [hspec] with q hq b y
    obtain ⟨h1, h2, h3⟩ := hq
    simp only [hΞm, hΦm, hG, KineticRiesz.Impl.LaneC.FailIII.castCfg_castCfg, h1, h2]
  have haeP : ∀ᵐ q ∂μ, ∀ b y, Ξp b (G q) y = Φp b q y := by
    filter_upwards [hspec] with q hq b y
    obtain ⟨h1, h2, h3⟩ := hq
    simp only [hΞp, hΦp, hG, KineticRiesz.Impl.LaneC.FailIII.castCfg_castCfg, h1, h3]
    exact iso_kernel_eq (planeS d) hS (δ := δ) y b q.1 q.2.2.1
  have hAm := sum_branch_le_gen μ hmeas k 2 hC₁t hC₂t Ξm Φm hΦmm haeM
    (fun y => ENNReal.ofReal (failF δ s y)) hcm 2 (fun y => pair_kernel_gen_iso (planeS d) (δ := δ) (s := s) hPs.continuous hCnn hDens (fun q => q.1 • q.2.1)
      (fun _ hF => lintegral_pairParamLawIso_minus (planeS d) hπs.continuous.measurable hπpos
        hgs.measurable hπ0 hπ1 hϑ0 hϑ1 hg0 hg1 hF) y) hB
  have hAp := sum_branch_le_gen μ hmeas k 2 hC₁t hC₂t Ξp Φp hΦpm haeP
    (fun y => ENNReal.ofReal (failF δ s y)) hcm 2 (fun y => pair_kernel_gen_iso (planeS d) (δ := δ) (s := s) hPs.continuous hCnn hDens (fun q => q.1 • planeS d q.2.2.1)
      (fun _ hF => lintegral_pairParamLawIso_plus (planeS d) hS hπs.continuous.measurable hπpos
        hgs.measurable hπ0 hπ1 hϑ0 hϑ1 hg0 hg1 hF) y) hB
  have hPL : prodLaw (failF δ s) k B =
      ∫⁻ ys in B, ∏ l, ENNReal.ofReal (failF δ s (ys l)) ∂(volume : Measure (Config d k)) :=
    prodLaw_apply hfpd.1 hfc.measurable k hB
  -- the per-member bounds
  have hper : ∀ a : Fin k → Fin 2,
      ENNReal.ofReal (1 - ε₀) * ((failMixIso (planeS d) hd δ s lam j n).map
          (pick (secIdx g (fun l => Fin.cast hm.symm (a l))))) B ≤
        2⁻¹ * ((∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξm (a l) (θs l) (y l)
              ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => internalLawIso (planeS d) hd δ s lam N)) +
          ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξp (a l) (θs l) (y l)
              ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => internalLawIso (planeS d) hd δ s lam N)) := by
    intro a
    have hsel := @hn (fun i : Fin n => ∃ l, g l = i) (Classical.decPred _) (@card_sel_le n k g (Classical.decPred _))
      (pick (secIdx g (fun l => Fin.cast hm.symm (a l)))) (measurable_pick _) B hB
    refine hsel.trans ?_
    gcongr
    · exact hm1 g hg a B hB
    · have := hm2 g hg a (phaseMap (planeS d) ⁻¹' B) (measurableSet_phaseMap_preimage _ hB)
      refine this.trans (le_of_eq ?_)
      refine lintegral_congr fun θs => ?_
      rw [lintegral_phaseMap_preimage (planeS d) (isSec5Symmetry_planeS d)]
      rfl
  simp only [hint] at hper
  have hsum : ∑ a' : Fin k → Fin (grpSize d), ((failMixIso (planeS d) hd δ s lam j n).map (pick (secIdx g a'))) B =
      ∑ a : Fin k → Fin 2, ((failMixIso (planeS d) hd δ s lam j n).map
        (pick (secIdx g (fun l => Fin.cast hm.symm (a l))))) B :=
    sum_cast hm (fun a' => ((failMixIso (planeS d) hd δ s lam j n).map (pick (secIdx g a'))) B)
  have h2k : (grpSize d : ℝ≥0∞) = 2 := by rw [hm]; norm_num
  rw [hsum, Finset.mul_sum, h2k]
  calc ∑ a : Fin k → Fin 2, ENNReal.ofReal (1 - ε₀) * ((failMixIso (planeS d) hd δ s lam j n).map
          (pick (secIdx g (fun l => Fin.cast hm.symm (a l))))) B
      ≤ ∑ a : Fin k → Fin 2, 2⁻¹ * ((∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξm (a l) (θs l) (y l)
              ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ.map G)) +
          ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξp (a l) (θs l) (y l)
              ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ.map G)) :=
        Finset.sum_le_sum fun a _ => hper a
    _ = 2⁻¹ * ((∑ a : Fin k → Fin 2, ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξm (a l) (θs l) (y l)
              ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ.map G)) +
          ∑ a : Fin k → Fin 2, ∫⁻ θs, C₁ * (C₂ * ∫⁻ y in B, ∏ l, Ξp (a l) (θs l) (y l)
              ∂(volume : Measure (Config d k))) ∂(Measure.pi fun _ : Fin k => μ.map G)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2⁻¹ * (C₁ * (C₂ * (2 ^ k * ∫⁻ y in B, ∏ l, ENNReal.ofReal (failF δ s (y l))
              ∂(volume : Measure (Config d k)))) +
          C₁ * (C₂ * (2 ^ k * ∫⁻ y in B, ∏ l, ENNReal.ofReal (failF δ s (y l))
              ∂(volume : Measure (Config d k))))) := by gcongr
    _ = C₁ * C₂ * 2 ^ k * prodLaw (failF δ s) k B := by
        rw [hPL, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_mul]
        ring


theorem i3dk_core_iso {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hm0 : 0 < grpSize d)
    (hZ : ∀ {η : ℝ}, 0 < η → ∀ᶠ j : ℕ in atTop,
      ((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
        (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹ ≤ 1 + η)
    (hPG : ∀ {lam : ℝ}, 0 < lam → ∀ {mm : ℝ≥0}, 1 < mm → ∀ (k j : ℕ) {ε₀ ε₁ : ℝ}, 0 < ε₀ → 0 < ε₁ →
      ∀ᶠ n : ℕ in atTop, ∀ g : Fin k → Fin n, Function.Injective g → ∀ B : Set (Config d k),
        MeasurableSet B →
        ENNReal.ofReal (1 - ε₀) *
            ∑ a : Fin k → Fin (grpSize d), ((failMixIso (planeS d) hd δ s lam j n).map (pick (secIdx g a))) B ≤
          (ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
              (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k *
            (ENNReal.ofReal (1 + ε₁) ^ k * (mm : ℝ≥0∞))) * (grpSize d : ℝ≥0∞) ^ k *
            prodLaw (failF δ s) k B) :
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        ENNReal.ofReal (1 - ε) •
            ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                  Function.Injective fun i : Fin k =>
                    grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                  Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
                (failMixIso (planeS d) hd δ s lam j n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
          prodLaw (failF δ s) k := by
  intro lam hlam k hk ε hε
  by_cases hε1 : 1 ≤ ε
  · refine Eventually.of_forall fun j => Eventually.of_forall fun n hkn => ?_
    rw [ENNReal.ofReal_of_nonpos (by linarith), zero_smul]
    exact Measure.zero_le _
  push Not at hε1
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ (1 - ε) * (1 + η) ^ (2 * k + 1) ≤ 1 - η := by
    have hc : Continuous fun η : ℝ => (1 - ε) * (1 + η) ^ (2 * k + 1) + η := by fun_prop
    have h0 : (1 - ε) * (1 + (0 : ℝ)) ^ (2 * k + 1) + 0 < 1 := by simp; linarith
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (1 - ε) * (1 + η) ^ (2 * k + 1) + η < 1 :=
      ((hc.tendsto 0).eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    obtain ⟨η, h2, h3⟩ := (h1.and (self_mem_nhdsWithin : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioi (0 : ℝ))).exists
    exact ⟨η, h3, by linarith⟩
  set mm : ℝ≥0 := Real.toNNReal (1 + η) with hmmdef
  have hmm : 1 < mm := by
    have : ((1 : ℝ≥0) : ℝ) < (mm : ℝ) := by
      simp only [hmmdef, NNReal.coe_one, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 1 + η)]
      linarith
    exact_mod_cast this
  have hmmE : (mm : ℝ≥0∞) = ENNReal.ofReal (1 + η) := rfl
  filter_upwards [hZ hη0] with j hj
  filter_upwards [hPG hlam hmm k j hη0 hη0, eventually_ge_atTop k] with n hn hkn
  intro hk'
  rw [labelAvg_eq hk' (failMixIso (planeS d) hd δ s lam j n)]
  refine Measure.le_iff.2 fun B hB => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  have hbound := avg_bound hm0 hkn (failMixIso (planeS d) hd δ s lam j n) (prodLaw (failF δ s) k) (ENNReal.ofReal (1 - η))
    (ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
              (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k *
            (ENNReal.ofReal (1 + η) ^ k * (mm : ℝ≥0∞)))
    (fun g hg B hB => hn g hg B hB) hB
  have hW : ENNReal.ofReal (((∫ x in closedBall (0 : Pos d) (radIn j δ.ρC), δ.rC ‖x‖) *
              (∫ x in closedBall (0 : Pos d) (radIn j δ.ρP), δ.rP ‖x‖))⁻¹) ^ k *
            (ENNReal.ofReal (1 + η) ^ k * (mm : ℝ≥0∞)) ≤ ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) := by
    rw [ENNReal.ofReal_pow (by linarith), hmmE]
    calc _ ≤ ENNReal.ofReal (1 + η) ^ k * (ENNReal.ofReal (1 + η) ^ k * ENNReal.ofReal (1 + η)) := by
          gcongr
      _ = _ := by ring
  have hw0 : 0 < (1 + η) ^ (2 * k + 1) := by positivity
  have hne0 : ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) ≠ 0 := (ENNReal.ofReal_pos.2 hw0).ne'
  have hnet : ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) ≠ ∞ := ENNReal.ofReal_ne_top
  have hc : ENNReal.ofReal (1 - ε) * ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) ≤ ENNReal.ofReal (1 - η) := by
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set A := ((((Finset.univ.filter fun φ : Fin k → Fin (grpSize d * n) =>
          Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (φ i)).card : ℝ≥0∞)⁻¹) •
      ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin (grpSize d * n) =>
          Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (φ i)),
        (failMixIso (planeS d) hd δ s lam j n).map (pick φ)) B with hA
  refine (ENNReal.mul_le_mul_iff_right hne0 hnet).1 ?_
  calc ENNReal.ofReal ((1 + η) ^ (2 * k + 1)) * (ENNReal.ofReal (1 - ε) * A)
      = (ENNReal.ofReal (1 - ε) * ENNReal.ofReal ((1 + η) ^ (2 * k + 1))) * A := by ring
    _ ≤ ENNReal.ofReal (1 - η) * A := by gcongr
    _ ≤ _ := hbound.trans (by gcongr)

theorem i3d_of_i3dk_iso (hd₄ : 4 ≤ d) (δ : FailData d) {s : ℝ} (hs : 0 < s ∧ s < d)
    (hDk : ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        ENNReal.ofReal (1 - ε) •
            ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                  Function.Injective fun i : Fin k =>
                    grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                  Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
                (failMixIso (planeS d) (by omega) δ s lam j n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
          prodLaw (failF δ s) k) :
    ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ h1 : 1 ≤ grpSize d * n,
        (ENNReal.ofReal (1 - ε) • planeLaunch hd₄ δ s j lam n).map (fun Z => Z ⟨0, h1⟩) ≤
          densMeas (failF δ s) := by
  intro lam hlam ε hε
  filter_upwards [hDk lam hlam 1 le_rfl ε hε] with j hj
  filter_upwards [hj] with n hn h1
  rw [planeLaunch_eq_symmLaw hd₄ hs hlam]
  exact i3dk_one_imp_i3d (failF δ s) (failMixIso (planeS d) (by omega) δ s lam j n) (ENNReal.ofReal (1 - ε)) h1 (hn h1)


/-- The full I3-Dk estimate for the normalized non-axial plane launch. -/
theorem actual_plane_I3Dk (hd₄ : 4 ≤ d) {s : ℝ} (hs : 0 < s ∧ s < d) {g₀ : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g₀ kap (planeBand d kap) (bandGroup d)) :
    let δ := data hd₄ s g₀
    ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ hk : k ≤ grpSize d * n,
        ENNReal.ofReal (1 - ε) •
            ((((Finset.univ.filter fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                  Function.Injective fun i : Fin k =>
                    grpIdx (m := grpSize d) (σ (Fin.castLE hk i))).card : ℝ≥0∞)⁻¹) •
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (grpSize d * n)) =>
                  Function.Injective fun i : Fin k => grpIdx (m := grpSize d) (σ (Fin.castLE hk i))),
                (failMixIso (planeS d) (by omega) δ s lam j n).map fun Z (i : Fin k) => Z (σ (Fin.castLE hk i))) ≤
          prodLaw (failF δ s) k := by
  have hd : 2 ≤ d := by omega
  let δ := data hd₄ s g₀
  have hbase := isFailData_pairBundle hd (s := s) (Or.inl hs)
  exact i3dk_core_iso (δ := δ) hd (by rw [grpSize_two hd]; norm_num)
    (fun {η} hη => by simpa only [δ, data] using (eventually_Zinv_le hbase hη))
    (fun {lam} hlam {mm} hmm k j {ε₀ ε₁} hε₀ hε₁ =>
      pair_per_g_iso hd₄ hs hcap hlam hmm k j hε₀ hε₁)

theorem actual_plane_I3D (hd₄ : 4 ≤ d) {s : ℝ} (hs : 0 < s ∧ s < d) {g₀ : Pos d → ℝ}
    (hcap : IsSec5CapData (planeS d) g₀ kap (planeBand d kap) (bandGroup d)) :
    let δ := data hd₄ s g₀
    ∀ lam : ℝ, 0 < lam → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ h1 : 1 ≤ grpSize d * n,
        (ENNReal.ofReal (1 - ε) • planeLaunch hd₄ δ s j lam n).map (fun Z => Z ⟨0, h1⟩) ≤
          densMeas (failF δ s) :=
  i3d_of_i3dk_iso hd₄ (data hd₄ s g₀) hs (actual_plane_I3Dk hd₄ hs hcap)

end KineticRiesz.Pro.CovPlane
