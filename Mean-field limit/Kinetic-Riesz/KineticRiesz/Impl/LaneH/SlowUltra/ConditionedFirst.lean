module
public import KineticRiesz.Impl.LaneH.SlowUltra.ConditionedStageKL
public import KineticRiesz.Impl.LaneH.SlowUltra.MixDominance

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ENNReal ContDiff BoundedContinuousFunction
variable {d : ℕ}

def CompactStage.conditionedFirstLimit {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) : Measure (Phase d) :=
  (A.π.prod fairBool).bind (fun w => densMeas (gBr hd A.sol A.h w))

def CompactStage.conditionedFirstLaw {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (N : ℕ) : Measure (Phase d) :=
  if hN : 0 < N then
    if A.centralLaw N (A.jointEvent N) = 0 then densMeas f else
      (A.particleJointLaw N).map (Function.eval ⟨0,hN⟩)
  else densMeas f

theorem CompactStage.conditionedFirstLimit_le {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hfm : Measurable f) :
    A.conditionedFirstLimit ≤ ENNReal.ofReal (1+ε) • densMeas f := by
  have hπ := A.hπ
  have hB : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have hgM := measurable_g_joint hd A.hpos.le A.hsolM
  rw [CompactStage.conditionedFirstLimit,bind_densMeas_eq_withDensity _ hgM]
  unfold densMeas
  rw [← withDensity_smul _ hfm.ennreal_ofReal]
  exact withDensity_mono (ae_of_all _ fun z => (A.hmean z).trans_eq
    (ENNReal.ofReal_mul (by linarith [A.hpos,A.hsmall] : 0 ≤ 1+ε)))

/-- The first-label of the actual weighted conditioned law converges to the
same averaged endpoint measure that supplies the pointwise reference cap. -/
theorem CompactStage.conditionedFirst_tendsto {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hMain : ThmMainAt d) (hs : 0 < s) (hr : EqRange d s)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀)
    (hf : IsProbDensity f) :
    IsProbabilityMeasure A.conditionedFirstLimit ∧
      (∀ N, IsProbabilityMeasure (A.conditionedFirstLaw N)) ∧
      ∀ ψ : Phase d →ᵇ ℝ,
        Tendsto (fun N => ∫ z, ψ z ∂A.conditionedFirstLaw N) atTop
          (𝓝 (∫ z, ψ z ∂A.conditionedFirstLimit)) := by
  have hsd : s < d := by linarith [eqRange_subcritical hr]
  have hπ₀ := A.hπ
  have hB : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let W := PacketParams d A.L × Bool
  let π : Measure W := A.π.prod fairBool
  have hπ : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (A.π.prod fairBool))
  let p (N : ℕ) (w : W) := A.successProb N w.1
  let πn (N : ℕ) := weightNormed π (p N)
  have hpM (N : ℕ) : Measurable (p N) := (A.successProb_measurable hs hsd hG N).comp measurable_fst
  have hp1 (N : ℕ) (w : W) : p N w ≤ 1 := A.successProb_le_one hGP N w.1
  have hπn (N : ℕ) : IsProbabilityMeasure (πn N) := weightNormed_probability π (hpM N) (hp1 N)
  have hpT : ∀ᵐ w ∂π, Tendsto (fun N => p N w) atTop (𝓝 1) := by
    apply ae_prodBool
    filter_upwards [A.ae_jointEvent_survival hMain hs hr hG hGK hGP] with w hw b
    have hh (N : ℕ) : p N (w,b) = 1 - prodLaw (gZero G₀ A.ℓ w) N (A.jointEvent N)ᶜ := by
      have := LaneE.prodLaw_isProbabilityMeasure (G4b.isProbDensity_gZero A.hL hGP A.hℓ w) N
      have he := measure_compl (μ := prodLaw (gZero G₀ A.ℓ w) N)
        (A.jointEvent_measurable hs hsd N).compl (measure_ne_top _ _)
      change prodLaw (gZero G₀ A.ℓ w) N (A.jointEvent N) = _
      simpa only [compl_compl,measure_univ] using he
    simp_rw [hh]
    simpa only [tsub_zero] using ENNReal.Tendsto.sub
      (tendsto_const_nhds (x := (1:ℝ≥0∞))) hw (Or.inl ENNReal.one_ne_top)
  obtain ⟨hπac,hπL⟩ := weightNormed_l1_tendsto π hpM hp1 hpT
  let g := gBr hd A.sol A.h
  let C (N : ℕ) (w : W) := A.condEndLaw hs hsd w N
  have hCm (N : ℕ) : Measurable (C N) := A.condEndLaw_measurable hs hsd hG N
  have hC (N : ℕ) (w : W) : IsProbabilityMeasure (C N w) :=
    conditionedTransformedLaw_probability (t:=branchTime A.h w.2) hs hsd (branchPhase hd w.2)
      (G4b.isProbDensity_gZero A.hL hGP A.hℓ w.1) hf A.jointEvent N
  have hfP : IsProbabilityMeasure (densMeas f) := LaneE.densMeas_isProbabilityMeasure hf
  let E (N : ℕ) (w : W) := if hN : 0 < N then (C N w).map (Function.eval ⟨0,hN⟩) else densMeas f
  have hEm (N : ℕ) : Measurable (E N) := by
    by_cases hn : 0 < N
    · simp only [E,dite_eq_left hn]
      exact (Measure.measurable_map _ (measurable_pi_apply _)).comp (hCm N)
    · simpa only [E,dite_eq_right hn] using (measurable_const : Measurable (fun _ : W => densMeas f))
  have hEp (N : ℕ) (w : W) : IsProbabilityMeasure (E N w) := by
    by_cases hn : 0 < N
    · simp only [E,dite_eq_left hn]
      exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply ⟨0,hn⟩).aemeasurable).2 (hC N w)
    · simpa only [E,dite_eq_right hn] using hfP
  let M := fun w : W => densMeas (g w)
  let M' := probFamilyFallback (densMeas f) M
  have hMm : Measurable M := measurable_densMeas_family (measurable_g_joint hd A.hpos.le A.hsolM)
  have hM'm := probFamilyFallback_measurable hMm (densMeas f)
  have hM'p := probFamilyFallback_prob (densMeas f) M
  have hM' : M' =ᵐ[π] M := ae_fallback_of_probability π (densMeas f) M
    ((endpoint_branch_probability hd hs hsd A.hpos A.π
      (ae_of_all _ fun w => G4b.isProbDensity_gZero A.hL hGP A.hℓ w) A.hsol).mono
       (fun _ hw => LaneE.densMeas_isProbabilityMeasure hw))
  let K := probKernelOfFamily M' hM'm hM'p
  let Kn (N : ℕ) := probKernelOfFamily (E N) (hEm N) (hEp N)
  have hK : IsMarkovKernel K := probKernelOfFamily_markov M' hM'm hM'p
  have hKn (N : ℕ) : IsMarkovKernel (Kn N) := probKernelOfFamily_markov (E N) (hEm N) (hEp N)
  have hL := A.ae_condEnd_first_tendsto hMain hs hr hG hGK hGP
  have hKlim : ∀ᵐ w ∂π, ∀ ψ : Phase d →ᵇ ℝ, Tendsto (fun n => ∫ z, ψ z ∂Kn n w) atTop
      (𝓝 (∫ z, ψ z ∂K w)) := by
    filter_upwards [hL,hM'] with w hw he ψ
    change Tendsto (fun n => ∫ z, ψ z ∂E n w) atTop (𝓝 (∫ z, ψ z ∂M' w))
    rw [he]
    refine (hw ψ).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    simp only [C,E,dite_eq_left hN]
  have hS : (π ⊗ₘ K).snd = A.conditionedFirstLimit := by
    rw [Measure.snd_compProd]; exact Measure.bind_congr_right hM'
  have hEq (N : ℕ) (hn : 0 < N) (hp0 : A.centralLaw N (A.jointEvent N) ≠ 0) :
      (πn N ⊗ₘ Kn N).snd = A.conditionedFirstLaw N := by
    rw [Measure.snd_compProd]
    change (πn N).bind (E N) = _
    simp only [CompactStage.conditionedFirstLaw,dite_eq_left hn,ite_eq_right hp0,E]
    rw [← Measure.map_bind (hCm N).aemeasurable (measurable_pi_apply _).aemeasurable]
    rw [A.condEnd_bind_eq hs hsd hG hGP hf N hp0]
  have hP₀ : IsProbabilityMeasure A.conditionedFirstLimit := by rw [← hS]; infer_instance
  refine ⟨hP₀,fun N => ?_,?_⟩
  · by_cases hn : 0 < N
    · by_cases hp0 : A.centralLaw N (A.jointEvent N) = 0
      · simpa only [CompactStage.conditionedFirstLaw,dite_eq_left hn,ite_eq_left hp0] using hfP
      · rw [← hEq N hn hp0]; infer_instance
    · simpa only [CompactStage.conditionedFirstLaw,dite_eq_right hn] using hfP
  · intro ψ
    have hh := kernel_joint_narrow π πn K Kn hπac hπL hKlim (ψ.compContinuous ⟨Prod.snd,continuous_snd⟩)
    simp only [BoundedContinuousFunction.compContinuous_apply,ContinuousMap.coe_mk] at hh
    have he (μ : Measure (W × Phase d)) :
        (∫ z, ψ z.2 ∂μ) = ∫ z, ψ z ∂μ.snd :=
      (integral_map measurable_snd.aemeasurable ψ.continuous.aestronglyMeasurable).symm
    simp_rw [he,hS] at hh
    refine hh.congr' ?_
    have hSur := A.jointEvent_probability_tendsto hMain hs hr hG hGK hGP
    filter_upwards [eventually_gt_atTop (0:ℕ),hSur.eventually (eventually_gt_nhds
      (by norm_num : (0:ℝ≥0∞) < 1))] with N hn hp
    rw [hEq N hn hp.ne']

end KineticRiesz.Impl.LaneH.SlowUltra
