module
public import KineticRiesz.Impl.LaneH.SlowUltra.ConditionedFirst
public import KineticRiesz.Impl.LaneH.SlowUltra.StageParticleEnergy

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology ProbabilityTheory InformationTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal ContDiff
variable {d : ℕ}

theorem CompactStage.jointLaw_prob_sym {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hs : 0 < s) (hsd : s < d) (hG : ContDiff ℝ ∞ G₀) (hGP : IsProbDensity G₀)
    (hf : IsProbDensity f) (N : ℕ) (hS : A.centralLaw N (A.jointEvent N) ≠ 0) :
    IsProbabilityMeasure (A.particleJointLaw N) ∧ IsSymmetric (A.particleJointLaw N) := by
  have := A.hπ
  have hB : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let π := weightNormed (A.π.prod fairBool) (fun w => A.successProb N w.1)
  have hπ : IsProbabilityMeasure π := weightNormed_probability _
    ((A.successProb_measurable hs hsd hG N).comp measurable_fst) (fun w => A.successProb_le_one hGP N w.1)
  have hM := A.condEndLaw_measurable hs hsd hG N
  have hP (w : PacketParams d A.L × Bool) : IsProbabilityMeasure (A.condEndLaw hs hsd w N) :=
    conditionedTransformedLaw_probability (t:=branchTime A.h w.2) hs hsd (branchPhase hd w.2)
      (G4b.isProbDensity_gZero A.hL hGP A.hℓ w.1) hf A.jointEvent N
  have hPs (w : PacketParams d A.L × Bool) : IsSymmetric (A.condEndLaw hs hsd w N) :=
    conditionedTransformedLaw_symmetric (t:=branchTime A.h w.2) hs hsd (branchPhase hd w.2)
      (G4b.isProbDensity_gZero A.hL hGP A.hℓ w.1) hf
      (A.jointEvent_measurable hs hsd) (fun _ => A.jointEvent_perm hs hsd) N
  rw [← A.condEnd_bind_eq hs hsd hG hGP hf N hS]
  refine ⟨⟨?_⟩,bind_isSymmetric _ hM hPs⟩
  rw [Measure.bind_apply .univ hM.aemeasurable]
  have he (w : PacketParams d A.L × Bool) : A.condEndLaw hs hsd w N univ = 1 :=
    have := hP w; measure_univ
  simp only [he,lintegral_const,measure_univ,mul_one]

theorem CompactStage.joint_particle_observation {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hMain : ThmMainAt d) (hs : 0 < s) (hr : EqRange d s) (hε : 0 ≤ ε)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀)
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) {φ : Pos d → ℝ} {L : ℝ≥0}
    (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφS : ∀ x, φ x + φ (swapFirstTwo hd x) ≤ 1)
    (hL : LipschitzWith L φ) :
    ∀ᶠ N in atTop,
      (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-vlasovEnergy s f| ∂A.particleJointLaw N) ≤
        ENNReal.ofReal (2*ε+δ) ∧
      ∀ i : Fin N, (∫ Z, φ ((particlePath (odeField s 1) T Z ⟨T,hT,le_rfl⟩) i).1 ∂A.particleJointLaw N) ≤
        1/2 + L*A.h*(1+2*(vlasovEnergy s f + 2*ε+δ)) := by
  have hsd : s < d := by linarith [eqRange_subcritical hr]
  filter_upwards [A.joint_particle_energy hMain hs hr hε hG hGK hGP hδ] with N hN
  refine ⟨hN.1,fun i => ?_⟩
  let P := ProbabilityTheory.cond (A.centralLaw N) (A.jointEvent N)
  have hP : IsProbabilityMeasure P := hN.2.1
  have hTest := (time_bound_eqTwoLaw_at_mean_energy hs hsd A.hpos.le hT (Nat.zero_lt_of_lt i.2)
    P hN.2.2.1 hN.2.2.2.1 (swapIso hd) hφb
    (fun x => by simpa only [swapIso_apply] using hφS x) hL).2.2 i
  have hPhiM := funext (endFlow_eq_exactFlowAt hs.le A.hpos.le (show -A.h ∈ Icc (-A.h) A.h from
    ⟨le_rfl,by linarith [A.hpos]⟩) (d:=d) (N:=N))
  have hPhiP := funext (endFlow_eq_exactFlowAt hs.le A.hpos.le (show A.h ∈ Icc (-A.h) A.h from
    ⟨by linarith [A.hpos],le_rfl⟩) (d:=d) (N:=N))
  rw [← hPhiM,← hPhiP] at hTest
  apply hTest.trans
  have hK := hN.2.2.2.2
  change (∫ Z, particleEnergy s Z ∂P) ≤ _ at hK
  have hLA : 0 ≤ (L:ℝ)*A.h := mul_nonneg L.coe_nonneg A.hpos.le
  gcongr

theorem CompactStage.jointLaw_dom_volume {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hA : A.CenterBounded)
    (hs : 0 < s) (hsd : s < d) (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀)
    (hGP : IsProbDensity G₀) (hf : IsProbDensity f) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, (2:ℝ≥0∞)⁻¹ ≤ A.centralLaw N (A.jointEvent N) →
      A.particleJointLaw N ≤ ENNReal.ofReal (2*C^N) • volume := by
  obtain ⟨C,_R,_V,hC,_,_,hEnv⟩ := A.central_envelope hd hA hs hsd hG hGK hGP
  refine ⟨C,hC,fun N hpN => ?_⟩
  have hπ₀ := A.hπ
  have hb : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let π := A.π.prod fairBool
  let p := fun w : PacketParams d A.L × Bool => A.successProb N w.1
  have hp : Measurable p := (A.successProb_measurable hs hsd hG N).comp measurable_fst
  let K := fun w : PacketParams d A.L × Bool => A.condEndLaw hs hsd w N
  have hK := A.condEndLaw_measurable hs hsd hG N
  have hm : (∫⁻ w, p w ∂π) = A.centralLaw N (A.jointEvent N) := by
    have hL := lintegral_prod (f := p) (μ := A.π) (ν := fairBool) hp.aemeasurable
    have hPm : Measurable (fun w => prodLaw (gZero G₀ A.ℓ w) N) :=
      measurable_pi_densMeas (F := gZero G₀ A.ℓ) (A.measurable_central hG) N
    rw [hL,CompactStage.centralLaw,mixtureProduct]
    rw [Measure.bind_apply (m := A.π) (f := fun w => prodLaw (gZero G₀ A.ℓ w) N)
      (A.jointEvent_measurable hs hsd N) hPm.aemeasurable]
    simp only [p,lintegral_const,measure_univ,mul_one]
    rfl
  have hp0 : A.centralLaw N (A.jointEvent N) ≠ 0 :=
    ((by norm_num : (0:ℝ≥0∞) < (2:ℝ≥0∞)⁻¹).trans_le hpN).ne'
  rw [← A.condEnd_bind_eq hs hsd hG hGP hf N hp0]
  apply Measure.le_iff.2
  intro S hS
  change (weightNormed π p).bind K S ≤ _
  have hKS : Measurable (fun w => K w S) := (Measure.measurable_coe hS).comp hK
  rw [Measure.bind_apply hS hK.aemeasurable,weightNormed_lintegral π hp (hm.trans_ne hp0) hKS,
    hm,Measure.smul_apply,smul_eq_mul]
  have hCv : ∀ᵐ w ∂π, p w * K w S ≤ ENNReal.ofReal (C^N) * volume S := by
    apply ae_prodBool
    filter_upwards [hEnv] with w hw b
    by_cases hpz : p (w,b) = 0
    · simp only [hpz,zero_mul,zero_le]
    · let E : Config d N ≃ᵐ Config d N :=
        (endFlowEquiv hs hsd (branchTime A.h b)).trans (branchConfig hd b N)
      have hEM : MeasurePreserving E volume volume := (branchConfig_measurePreserving hd b).comp
        (endFlow_measurePreserving hs hsd (branchTime A.h b))
      let P := prodLaw (gZero G₀ A.ℓ w) N
      have hP := LaneE.prodLaw_isProbabilityMeasure (G4b.isProbDensity_gZero A.hL hGP A.hℓ w) N
      have hpz' : P (A.jointEvent N) ≠ 0 := hpz
      have he : p (w,b) • K (w,b) = (P.restrict (A.jointEvent N)).map E := by
        unfold K CompactStage.condEndLaw conditionedTransformedLaw
        rw [ite_eq_right hpz']
        change P (A.jointEvent N) • (ProbabilityTheory.cond P (A.jointEvent N)).map E = _
        rw [← Measure.map_smul _ E.measurable.aemeasurable,prob_cond_smul_eq_restrict P hpz']
      have hsV : P.restrict (A.jointEvent N) ≤ ENNReal.ofReal (C^N) • volume :=
        Measure.restrict_le_self.trans
          (prodLaw_le_volume_of_cap (G4b.isProbDensity_gZero A.hL hGP A.hℓ w) hC.le hw.2.2.2.1)
      have hv := map_to_volume_dom hEM hsV
      have hh := he.symm ▸ hv
      exact hh S
  have hh := lintegral_mono_ae hCv
  rw [lintegral_const,measure_univ,mul_one] at hh
  have hpInv : (A.centralLaw N (A.jointEvent N))⁻¹ ≤ 2 := by
    simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hpN
  have hmcap : (2:ℝ≥0∞)*ENNReal.ofReal (C^N) = ENNReal.ofReal (2*C^N) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  simpa only [← mul_assoc,hmcap] using mul_le_mul' hpInv hh

end KineticRiesz.Impl.LaneH.SlowUltra
