module
public import KineticRiesz.Pro.CovPlaneDynamics
public import KineticRiesz.Impl.LaneG.FailEntMixK
public import KineticRiesz.Impl.LaneG.FailEntZeroUpper

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane
open MeasureTheory Set Filter InformationTheory ProbabilityTheory Topology Metric KineticRiesz
  KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
  KineticRiesz.Impl.LaneD.PairCentralSpec
open scoped ENNReal Nat
variable {d : ℕ}

section
variable (S : Pos d ≃ₗᵢ[ℝ] Pos d)

/-- The unpermuted endpoint mixture on the actual plane-exchange blocked law. -/
@[expose] def failMixIso (hd : 2 ≤ d) (δ : FailData d) (s lam : ℝ) (j : ℕ)
    (n : ℕ) : Measure (Config d (grpSize d * n)) :=
  let h := stepH δ.H (grpSize d * n)
  let μ := centralIso S hd δ s lam j n
  mixLaw (μ.map (exactFlowAt (odeField s lam) (-h) h (-h)))
    ((μ.map (exactFlowAt (odeField s lam) (-h) h h)).map (phaseMap S))

theorem internalGrp_le_core_iso (δ : FailData d) {s lam : ℝ} (hd : 2 ≤ d)
    {ρ₀ : Phase d → ℝ} {M : ℝ} (hMb : ∀ z, ρ₀ z ∈ Icc 0 M) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (internalLawIso S hd δ s lam N)]
    (hspec : ∀ᵐ q ∂(pairParamLawIso S δ.π δ.ϑ δ.g), ∃ k : PairParam d, IsPairParamDomain s k ∧
        k.1 = q.1 ∧ pairNMinus s k = q.2.1 ∧ pairNPlus s k = q.2.2.1 ∧ k.2.2.2.2 = q.2.2.2 ∧
        ∃ w, IsPairOrbit s lam N k w ∧ w 0 = pairCentral s lam N q)
    (hψ : (pairParamLawIso S δ.π δ.ϑ δ.g).map
        (fun q => (((N : ℝ) ^ (1 / s)) • (pairCentral s lam N q 0).1, (pairCentral s lam N q 0).2)) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z))
    (cp : Measure (Pos d × Pos d)) [IsFiniteMeasure cp] {U : Set (Phase d)} (hU : MeasurableSet U)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hcp : ∀ A, MeasurableSet A → cp A ≤ ENNReal.ofReal c₁ * volume (A ∩ U)) :
    ∀ A, MeasurableSet A →
      (cp.prod (internalLawIso S hd δ s lam N)).map (grpPhase (groupOrbitOf s (lam / N))) A ≤
        ENNReal.ofReal (c₁ * (M * ((N : ℝ) ^ (1 / s)) ^ d) / 2 ^ (2 * d)) *
          volume (A ∩ castCfg (grpSize_two hd) ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹'
            (pmInv ⁻¹' (U ×ˢ (smulFst ((N : ℝ) ^ (1 / s)) ⁻¹' tsupport ρ₀))))) := by
  have hm := grpSize_two hd
  set L : ℝ := (N : ℝ) ^ (1 / s) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.2 hN) _
  set P := pairParamLawIso S δ.π δ.ϑ δ.g with hPdef
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Pos d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have : NullSingletonClass (volume : Measure (Pos d)) := inferInstance
  have : NullSingletonClass (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  -- AEMeasurability of the rescaled central phase (else its law would be a Dirac)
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
  have hW : ∀ᵐ X ∂(internalLawIso S hd δ s lam N),
      castCfg hm (groupOrbitOf s (lam / N) X 0) = castCfg hm X ∧
        castCfg hm X 1 = -castCfg hm X 0 := by
    simp only [groupOrbitOf_zero, true_and]
    rw [hint]
    refine (ae_map_iff hφm (measurableSet_eq_fun (f := fun X : Config d (grpSize d) => castCfg hm X 1)
      (g := fun X : Config d (grpSize d) => -castCfg hm X 0)
      ((measurable_pi_apply (1 : Fin 2)).comp (measurable_castCfg hm))
      ((measurable_pi_apply (0 : Fin 2)).comp (measurable_castCfg hm)).neg)).2 ?_
    filter_upwards [hanti] with q hq
    simpa [castCfg_castCfg] using hq
  have hθ : (internalLawIso S hd δ s lam N).map (fun X => (L • (castCfg hm X 0).1, (castCfg hm X 0).2)) =
      (volume : Measure (Phase d)).withDensity fun z => ENNReal.ofReal (ρ₀ z) := by
    have hgm : Measurable (fun X : Config d (grpSize d) => (L • (castCfg hm X 0).1, (castCfg hm X 0).2)) :=
      (measurable_smulFst L).comp ((measurable_pi_apply (0 : Fin 2)).comp (measurable_castCfg hm))
    rw [hint, AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hφm, ← hψ]
    congr 1
  exact pairGrp_le_cast hm hU (isClosed_tsupport _).measurableSet hc₁ ((hMb 0).1.trans (hMb 0).2) hL
    hcp hW (fun z => (hMb z).2) (fun z hz => image_eq_zero_of_notMem_tsupport hz) hθ

theorem failMix_le_of_centralIso (hd : 2 ≤ d) (δ : FailData d) {s lam : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hlam : 0 < lam) (j n : ℕ)
    [IsProbabilityMeasure (centralIso S hd δ s lam j n)] {K : ℝ}
    (hK : ∀ A, MeasurableSet A →
      centralIso S hd δ s lam j n A ≤ ENNReal.ofReal K * volume A) :
    IsProbabilityMeasure (failMixIso S hd δ s lam j n) ∧
      ∀ A, MeasurableSet A → failMixIso S hd δ s lam j n A ≤ ENNReal.ofReal (2 * K) * volume (A ∩ univ) := by
  set N := grpSize d * n with hN
  set h := stepH δ.H N with hhdef
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set μc := centralIso S hd δ s lam j n with hμc
  have htm : -h ∈ Icc (-h) h := left_mem_Icc.2 (by linarith)
  have htp : h ∈ Icc (-h) h := right_mem_Icc.2 (by linarith)
  have hK' : ∀ A, MeasurableSet A → μc A ≤ ENNReal.ofReal K * volume (A ∩ univ) := fun A hA => by
    rw [inter_univ]; exact hK A hA
  have hμS : μc (univ : Set (Config d N))ᶜ = 0 := by simp
  obtain ⟨-, -, hTmc, hTmb⟩ := map_exactFlowAt_le_endSet hs hlam hh htm MeasurableSet.univ hK' hμS
  obtain ⟨hTp', -, hTpc', hTpb'⟩ := map_exactFlowAt_le_endSet hs hlam hh htp MeasurableSet.univ hK' hμS
  obtain ⟨-, -, hTpc, hTpb⟩ := map_phaseMap_le S hTp' hTpb' hTpc'
  have hfm : failMixIso S hd δ s lam j n =
      mixLaw (μc.map (exactFlowAt (odeField s lam) (-h) h (-h)))
        ((μc.map (exactFlowAt (odeField s lam) (-h) h h)).map (phaseMap S)) := rfl
  have hmix := mixLaw_le_of_le hTmb hTpb hTmc hTpc
  rw [← hfm] at hmix
  have hEm := measurable_exactFlowAt (N := N) hs hlam hh htm
  have hEp := measurable_exactFlowAt (N := N) hs hlam hh htp
  refine ⟨?_, fun A hA => (hmix.2 A hA).trans (by gcongr; exact subset_univ _)⟩
  rw [hfm]
  have : IsProbabilityMeasure (μc.map (exactFlowAt (odeField s lam) (-h) h (-h))) :=
    (Measure.isProbabilityMeasure_map_iff hEm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((μc.map (exactFlowAt (odeField s lam) (-h) h h)).map
      (phaseMap S)) := by
    have : IsProbabilityMeasure (μc.map (exactFlowAt (odeField s lam) (-h) h h)) :=
      (Measure.isProbabilityMeasure_map_iff hEp.aemeasurable).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff (measurable_phaseMap' _).aemeasurable).2 inferInstance
  constructor
  rw [mixLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

end

theorem exists_planeMix_le_pair (hd : 4 ≤ d) {s lam : ℝ} (hs : 0 < s) (hsd : s < d) (hlam : 0 < lam)
    {g : Pos d → ℝ} (hcap : IsSec5CapData (planeS d) g kap (planeBand d kap) (bandGroup d)) (j : ℕ) :
    let δ := data hd s g
    ∃ c₁ M : ℝ, 0 < c₁ ∧ 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      IsProbabilityMeasure (failMixIso (planeS d) (by omega) δ s lam j n) ∧
      ∀ A, MeasurableSet A → failMixIso (planeS d) (by omega) δ s lam j n A ≤
        ENNReal.ofReal (2 * ((((1 : ℝ) / 2) ^ (n + 1))⁻¹ *
          (c₁ * (M * ((((grpSize d * n : ℕ) : ℝ)) ^ (1 / s)) ^ d) / 2 ^ (2 * d)) ^ n)) *
          volume (A ∩ univ) := by
  let δ := data hd s g
  have hd₂ : 2 ≤ d := by omega
  have hbase := isFailData_pairBundle hd₂ (s := s) (Or.inl ⟨hs, hsd⟩)
  have hbase_parts := hbase
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hbase_parts
  obtain ⟨hπs, hπ0, hπ1, -, hπI, -, hϑ0, hϑ1, -, -⟩ := hpair hd₂
  have hg0 := hcap.2.2.2.2.1
  have hg1 := hcap.2.2.2.2.2.2.1
  have hspec := pairCentral_spec_ae_iso (planeS d) δ hs.le hlam hπs.continuous hπI hcap
  obtain ⟨ρ₀, -, ⟨M₀, hMb⟩, -, hρ⟩ := actual_plane_pair_density hd ⟨hs, hsd⟩ hlam hcap
  have hM₀ : 0 ≤ M₀ := (hMb 0).1.trans (hMb 0).2
  have hMb' : ∀ z, ρ₀ z ∈ Icc 0 (M₀ + 1) := fun z => ⟨(hMb z).1, (hMb z).2.trans (by linarith)⟩
  obtain ⟨Kc, hKc0, hKc⟩ := exists_cpLaw_le hbase j
  set U : Set (Phase d) := Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
    Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP) with hUdef
  have hU : MeasurableSet U :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hKc1 : ∀ A, MeasurableSet A → cpLaw δ j A ≤ ENNReal.ofReal (Kc + 1) * volume (A ∩ U) :=
    fun A hA => by
      have h0 : cpLaw δ j A ≤ ENNReal.ofReal Kc * volume (A ∩ U) := hKc A hA
      exact h0.trans (by gcongr <;> linarith)
  refine ⟨Kc + 1, M₀ + 1, by linarith, by linarith, ?_⟩
  filter_upwards [eventually_allowed_ge hs hsd hbase j, eventually_ge_atTop 1] with n hal hn1
  set N := grpSize d * n with hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by rw [grpSize_two hd₂]; norm_num)
    (by omega))
  have := isProbabilityMeasure_internalLawIso (planeS d) hd₂ δ _ hlam N hN1
    hπ0 hπ1 hϑ0 hϑ1 hg0 hg1 hs.le hπs.continuous hπI hcap
  have : IsProbabilityMeasure (cpLaw δ j) := by
    have hcp := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hbase j
    exact hcp
  have hpA := hal (internalLawIso (planeS d) hd₂ δ s lam N)
  have hp : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  have hcl : IsProbabilityMeasure (centralLaw (cpLaw δ j) (internalLawIso (planeS d) hd₂ δ s lam N)
      (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
      (fun X => groupOrbitOf s (lam / (N : ℕ)) X)) :=
    isProbabilityMeasure_centralLaw _ _ _ _
      (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hp) hpA))
  set L : ℝ := (N : ℝ) ^ (1 / s) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.2 hN1) _
  have hgrp := internalGrp_le_core_iso (planeS d) δ hd₂ hMb' hN1 (hspec N hN1)
    (hρ N hN1) (cpLaw δ j) hU (by linarith) hKc1
  set T₁ : Set (Config d (grpSize d)) := castCfg (grpSize_two hd₂) ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹'
    (pmInv ⁻¹' (U ×ˢ (smulFst L ⁻¹' tsupport ρ₀)))) with hT₁def
  have hT₁ : MeasurableSet T₁ :=
    measurable_castCfg _ (MeasurableEquiv.finTwoArrow.measurable
      (measurable_pmInv (hU.prod (measurable_smulFst L (isClosed_tsupport _).measurableSet))))
  have hW : AEMeasurable (grpPhase (fun X => groupOrbitOf s (lam / (N : ℕ)) X))
      ((cpLaw δ j).prod (internalLawIso (planeS d) hd₂ δ s lam N)) := by
    have : grpPhase (fun X => groupOrbitOf s (lam / (N : ℕ)) X) =
        fun (ω : (Pos d × Pos d) × Config d (grpSize d)) a => (ω.1.1 + (ω.2 a).1, ω.1.2 + (ω.2 a).2) := by
      funext ω a; simp [grpPhase, groupOrbitOf_zero]
    rw [this]
    exact (by fun_prop : Measurable _).aemeasurable
  have hK₁ : 0 ≤ (Kc + 1) * ((M₀ + 1) * L ^ d) / 2 ^ (2 * d) := by
    have : 0 ≤ Kc + 1 := by linarith
    positivity
  have hcK := centralLaw_le (cpLaw δ j) (internalLawIso (planeS d) hd₂ δ s lam N)
    (fun C P => IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n C P)
    (fun X => groupOrbitOf s (lam / (N : ℕ)) X) hT₁ hK₁ hp hW hgrp hpA
  have : IsProbabilityMeasure (centralIso (planeS d) hd₂ δ s lam j n) := hcl
  exact failMix_le_of_centralIso (planeS d) hd₂ δ (Or.inl ⟨hs, hsd⟩) hlam j n
    (fun A hA => (hcK A hA).trans (by gcongr <;> exact inter_subset_left))

end KineticRiesz.Pro.CovPlane
