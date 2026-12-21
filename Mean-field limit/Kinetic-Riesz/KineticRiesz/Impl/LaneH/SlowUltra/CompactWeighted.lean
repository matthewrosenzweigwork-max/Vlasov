module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactExtend
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactLength
public import KineticRiesz.Impl.LaneH.Packet.MomentId
public import KineticRiesz.Impl.LaneH.Packet.FreeFlow
public import KineticRiesz.Impl.LaneE.SingIBP
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.vlasovTStar
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneD.LocalCont
open KineticRiesz.Impl.LaneH.Packet
open scoped ContDiff ENNReal NNReal
variable {d : ℕ}

theorem eqRange_subcritical {s : ℝ} (hr : EqRange d s) : s+1 < d := by
  rcases hr with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨hd,h⟩
  · norm_num at ⊢; linarith [Real.lt_sqrt (show (4:ℝ) ≥ 0 by norm_num) |>.2 (by norm_num : (4:ℝ)^2 < 22)]
  · norm_num at ⊢; linarith
  · norm_num at ⊢; linarith
  · have h' : (5:ℝ) ≤ d := by exact_mod_cast hd
    linarith

/-- The density-derivative force of the classical solution is the original
singular force in the weighted characteristic problem (not a cutoff). -/
theorem compact_force_eq {s : ℝ} (hs : 0 < s) (hsd : s+1 < d) {f : Phase d → ℝ}
    (hf : IsProbDensity f) (hfs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Pos d) :
    Integrable (fun z : Phase d => f z • rieszForce s (x-z.1)) ∧
      vlasovForce (rieszForce s) f x = rieszFieldSmooth s f x := by
  obtain ⟨hρ,hρc,_⟩ := regularity_of_smooth_compact hs (by linarith : s < (d:ℝ)) hfs hc
  have hd : 1 ≤ d := by
    by_contra hn
    have hd0 : d = 0 := by omega
    simp [hd0] at hsd
    linarith
  let F : Phase d → Pos d := fun z => f z • rieszForce s (x-z.1)
  have hM : AEStronglyMeasurable F ((volume : Measure (Pos d)).prod volume) :=
    (hfs.continuous.measurable.smul ((KineticRiesz.LaneA.measurable_rieszForce s).comp
      (measurable_const.sub measurable_fst))).aestronglyMeasurable
  have hsec (y : Pos d) : Integrable (fun v => f (y,v)) := by
    obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Phase d)).1 hc.isCompact.isBounded
    refine (hfs.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (K := Metric.closedBall (0 : Pos d) R) (isCompact_closedBall _ _) (fun v hv => ?_))
    change f (y,v) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hh
    apply hv
    have h := hR hh
    rw [Metric.mem_closedBall,dist_zero_right] at h ⊢
    exact (norm_snd_le (y,v)).trans h
  have hK := KineticRiesz.LaneA.locallyIntegrable_rieszForce hd hs.le hsd
  have hIR : Integrable F := by
    apply (integrable_prod_iff hM).mpr
    refine ⟨ae_of_all _ (fun y => ?_),?_⟩
    · change Integrable (fun v => f (y,v) • rieszForce s (x-y))
      exact (hsec y).smul_const _
    · have hKn : LocallyIntegrable (fun y : Pos d => ‖rieszForce s y‖) volume := fun y => (hK y).norm
      have hI₀ := hKn.integrable_smul_left_of_hasCompactSupport
        (hρ.continuous.comp (continuous_const.sub continuous_id))
        (KineticRiesz.Impl.LaneH.hasCompactSupport_comp_sub hρc x)
      have hI := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hI₀
      refine hI.congr (ae_of_all _ fun y => ?_)
      change spatialDensity f (x-(x-y)) • ‖rieszForce s (x-y)‖ = ∫ v, ‖f (y,v) • rieszForce s (x-y)‖
      rw [sub_sub_cancel]
      have he (v : Pos d) : ‖f (y,v) • rieszForce s (x-y)‖ = f (y,v)*‖rieszForce s (x-y)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hf.1 _)]
      simp only [he,integral_mul_const,spatialDensity,smul_eq_mul]
  refine ⟨hIR,?_⟩
  rw [KineticRiesz.Impl.LaneE.SingIBP.rieszFieldSmooth_eq_integral hs.le hsd hρ hρc]
  unfold vlasovForce
  change (∫ z, F z ∂((volume : Measure (Pos d)).prod volume)) = _
  rw [integral_prod _ hIR]
  change (∫ y, ∫ v, f (y,v) • rieszForce s (x-y)) = _
  simp_rw [integral_smul_const]
  change (∫ y, spatialDensity f y • rieszForce s (x-y)) = _
  have h := integral_sub_left_eq_self (fun y => spatialDensity f (x-y) • rieszForce s y) volume x
  simpa only [sub_sub_cancel] using h

/-- An actual compact smooth trajectory, through any positive witnessed time,
is a solution of the exact weighted characteristic problem with the same data. -/
theorem compact_smooth_to_weighted {s T : ℝ} (hs : 0 < s) (hsd : s+1 < d) (hT : 0 < T)
    {f₀ : Phase d → ℝ} (hprob : IsProbDensity f₀) (hfs : ContDiff ℝ ∞ f₀)
    (hc : HasCompactSupport f₀) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 T f) :
    ∃ Φ, IsWeightedCharSol (rieszForce s) (phaseWeight d) f₀ T f Φ := by
  have hsd' : s < (d:ℝ) := by linarith
  have hss : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs,hsd'⟩
  obtain ⟨Φ,hΦ⟩ := KineticRiesz.Impl.LaneH.G4b.exists_smoothCharFlow hss hf le_rfl hT.le
  obtain ⟨R,hR⟩ := (KineticRiesz.Impl.LaneA.lem_local s hss _ hprob
    (Or.inl ⟨hfs,hc⟩)).2.1 hc 1 0 T le_rfl hT.le f hf
  have hcS (t : ℝ) (ht : t ∈ Icc 0 T) : HasCompactSupport (f t) :=
    (isCompact_closedBall (0 : Phase d) R).of_isClosed_subset isClosed_closure (hR t ht)
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) := smooth_slice_probability hss hprob hT le_rfl hT.le hf t ht
  have hForce (t : ℝ) (ht : t ∈ Icc 0 T) (x : Pos d) :=
    compact_force_eq hs hsd (hp t ht) (sol_slice_contDiff hf ht) (hcS t ht) x
  have hMp := flow_mp hss hT hf hΦ
  refine ⟨Φ,⟨(fun t ht x => (hForce t ht x).1),hΦ.1,(fun t ht => (hMp t ht).1),?_,
    (fun t ht => (hp t ht).1),(fun t ht => (densMeas_map_flow hss hT hf hΦ ht).symm),?_,?_⟩⟩
  · intro z t ht
    simpa only [(hForce t ht (Φ t z).1).2,one_smul,Pi.zero_apply,add_zero] using hΦ.2 z t ht
  · intro t ht
    have hFF := sol_slice_contDiff hf ht
    have h2 : ContDiff ℝ 2 (f t) := hFF.of_le (by simp)
    have h1 : ContDiff ℝ 1 (fderiv ℝ (f t)) := h2.fderiv_right (by norm_num)
    exact ⟨hFF.of_le (by simp),h1.locallyLipschitz⟩
  · let S := Icc (0:ℝ) T ×ˢ Metric.closedBall (0 : Phase d) R
    let w := fun p : ℝ × Phase d => shearWeight (phaseWeight d) p.1 p.2
    have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hW : Continuous w := by
      change Continuous (fun p : ℝ × Phase d => phaseWeight d (p.2.1-p.1 • p.2.2,p.2.2))
      exact phaseWeight_smooth.continuous.comp (by fun_prop)
    have hWpos (p : ℝ × Phase d) : 0 < w p := phaseWeight_pos _
    obtain ⟨B,hB⟩ := hf.decay 2 0
    by_cases he : S.Nonempty
    · obtain ⟨p,hpS,hmin⟩ := hS.exists_isMinOn he hW.continuousOn
      let A := max B 0 / w p
      have hAp : 0 ≤ A := div_nonneg (le_max_right _ _) (hWpos p).le
      have hbd (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (z : Phase d) (j : ℕ) (hj : j ≤ 2) :
          ‖iteratedFDeriv ℝ j (f t) z‖ ≤ A*shearWeight (phaseWeight d) t z := by
        by_cases hz : z ∈ Metric.closedBall (0 : Phase d) R
        · have hm := hmin (show (t,z) ∈ S from ⟨ht,hz⟩)
          have hAw : A * w p = max B 0 := div_mul_cancel₀ _ (hWpos p).ne'
          have hbb := hB t ht z j hj
          rw [pow_zero,one_mul] at hbb
          exact (hbb.trans (le_max_left _ _)).trans
            (hAw ▸ mul_le_mul_of_nonneg_left hm hAp)
        · have hn : z ∉ tsupport (iteratedFDeriv ℝ j (f t)) :=
            fun hh => hz (hR t ht (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) j hh))
          rw [image_eq_zero_of_notMem_tsupport hn,norm_zero]
          exact mul_nonneg hAp (hWpos (t,z)).le
      refine ⟨A,fun t ht => ⟨?_,?_,?_⟩⟩
      · intro z
        have h := hbd t ht z 0 (by omega)
        rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg ((hp t ht).1 z)] at h
        exact h
      · intro z
        simpa only [norm_iteratedFDeriv_one] using hbd t ht z 1 (by omega)
      · refine ae_of_all _ fun z => ?_
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hbd t ht z 2 le_rfl
    · have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : f t = 0 := by
        funext z
        apply image_eq_zero_of_notMem_tsupport
        exact fun h => he ⟨(t,z),ht,hR t ht h⟩
      exact ⟨0,fun t ht => by simp [hz t ht,ContinuousLinearMap.opNorm_zero]⟩

end KineticRiesz.Impl.LaneH.SlowUltra
