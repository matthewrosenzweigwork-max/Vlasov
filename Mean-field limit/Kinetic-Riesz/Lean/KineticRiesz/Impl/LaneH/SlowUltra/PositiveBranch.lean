module
public import KineticRiesz.Impl.LaneH.SlowUltra.BranchPhase
public import KineticRiesz.Impl.LaneH.SlowUltra.SpecificEntropyLimit
public import KineticRiesz.Impl.LaneH.SlowUltra.StageEnvelope

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneH KineticRiesz.Impl.LaneD
open KineticRiesz.Impl.LaneH
open scoped ENNReal ContDiff BoundedContinuousFunction
variable {d : ℕ}

def branchConfig (hd : 2 ≤ d) (b : Bool) (N : ℕ) : Config d N ≃ᵐ Config d N :=
  MeasurableEquiv.piCongrRight (fun _ : Fin N => branchPhase hd b)

theorem branchPhase_norm (hd : 2 ≤ d) (b : Bool) (z : Phase d) : ‖branchPhase hd b z‖ = ‖z‖ := by
  cases b
  · rfl
  · exact (phaseIso (swapIso hd)).norm_map z

theorem branchConfig_prodLaw (hd : 2 ≤ d) (b : Bool) (N : ℕ)
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f) :
    (prodLaw f N).map (branchConfig hd b N) = prodLaw (f ∘ branchPhase hd b) N := by
  have := LaneE.densMeas_isProbabilityMeasure hf
  unfold prodLaw
  change (Measure.pi fun _ : Fin N => densMeas f).map (fun Z i => branchPhase hd b (Z i)) = _
  rw [Measure.pi_map_pi (fun _ : Fin N => (branchPhase hd b).measurable.aemeasurable),
    branchPhase_densMeas hd b hfm]

def CompactStage.positiveEndLaw {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ} {k : ℕ} {ε : ℝ}
    (A : CompactStage hd s f G₀ k ε) (w : PacketParams d A.L × Bool) (N : ℕ) : Measure (Config d N) :=
  ((prodLaw (gZero G₀ A.ℓ w.1) N).map (endFlow d N s (branchTime A.h w.2))).map (branchConfig hd w.2 N)

/-- The entropy limit outside EqRange uses only the absence of a genuine
smooth product counterexample. The two signed endpoints retain their own
flows; the second reference change is an exact isometric pushforward. -/
theorem CompactStage.ae_positiveEnd_entropy_limit {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hA : A.CenterBounded)
    (hs : 0 < s) (hsd : s < d) (hPOC : CompactPOC d s)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfp : ∀ z, 0 < f z)
    {C : ℝ} (hC : 0 ≤ C) (hFlog : ∀ z, |Real.log (f z)| ≤ C*(1+‖z‖)) :
    ∀ᵐ w ∂(A.π.prod fairBool),
      Tendsto (fun N : ℕ => (N:ℝ≥0∞)⁻¹ * klDiv (A.positiveEndLaw w N) (prodLaw f N))
        atTop (𝓝 (klDiv (densMeas (gBr hd A.sol A.h w)) (densMeas f))) := by
  have := A.hπ
  obtain ⟨_,_,_,_,_,_,hEnv⟩ := A.central_envelope hd hA hs hsd hG hGK hGP
  apply ae_prodBool
  filter_upwards [A.hsol,A.hKs,hEnv] with w hw hK hwEnv
  intro b
  let g := gZero G₀ A.ℓ w
  let t := branchTime A.h b
  let q := A.sol w t
  let S := branchPhase hd b
  let r := gBr hd A.sol A.h (w,b)
  let F := f ∘ S
  have hgp : IsProbDensity g := hwEnv.2.1
  have hgc : ContDiff ℝ ∞ g := hwEnv.1
  have hgK : HasCompactSupport g := (g4b_gZero_reg ⟨hG,hGK⟩ A.hℓ w).2
  have hgE : VlasovEnergyFinite s g := hwEnv.2.2.2.2.1
  have ht : t ∈ Icc (-A.h) A.h := by
    cases b
    · change -A.h ∈ Icc (-A.h) A.h
      exact ⟨le_rfl,by linarith [A.hpos]⟩
    · change A.h ∈ Icc (-A.h) A.h
      exact ⟨by linarith [A.hpos],le_rfl⟩
  have hqc := (SpatialDecay.contDiff_slice ht hw.1.smooth).continuous
  have hqp : IsProbDensity q := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hgp (by linarith [A.hpos])
    (neg_nonpos.mpr A.hpos.le) A.hpos.le hw.1 t ht
  have hrEq : r = q ∘ S := branch_density_eq hd A.sol A.h w b
  have hrK : tsupport r ⊆ A.K := by
    cases b
    · exact hK.1
    · exact hK.2
  have hqK : HasCompactSupport q := by
    cases b
    · exact A.hK.of_isClosed_subset (isClosed_tsupport _) hK.1
    · have hcp : HasCompactSupport (q ∘ phaseIso (swapIso hd)) :=
        A.hK.of_isClosed_subset (isClosed_tsupport _) hrK
      have hh := hcp.comp_homeomorph (phaseIso (swapIso hd)).symm.toHomeomorph
      have hqEq : (q ∘ phaseIso (swapIso hd)) ∘ (phaseIso (swapIso hd)).symm.toHomeomorph = q :=
        funext (fun z => congrArg q ((phaseIso (swapIso hd)).apply_symm_apply z))
      rwa [hqEq] at hh
  have hLog : (∫ z, Real.log (g z) ∂densMeas g) = ∫ z, Real.log (q z) ∂densMeas q := by
    symm
    cases b
    · exact continuum_log_const_bwd hs hsd A.hpos hgp hgc.continuous.measurable hw.1
    · exact continuum_log_const_fwd hs hsd A.hpos hgp hgc.continuous.measurable
        (LocalCont.sol_mono hw.1 (neg_nonpos.mpr A.hpos.le) le_rfl) ⟨A.hpos.le,le_rfl⟩
  have hWE (ψ : Phase d →ᵇ ℝ) : Tendsto (fun N => ∫ z, ψ z ∂firstEndpointLaw s t g N) atTop
      (𝓝 (∫ z, ψ z ∂densMeas q)) := by
    cases b
    · exact firstEndpointLaw_compact_backward hd hs hsd A.hpos hPOC hgp hgc hgK hw.1 ψ
    · exact firstEndpointLaw_compact_forward hd hs hsd A.hpos hPOC hgp hgc hgK
        (LocalCont.sol_mono hw.1 (neg_nonpos.mpr A.hpos.le) le_rfl) ψ
  have hFF : IsProbDensity F := branchPhase_density_prob hd b hf hfc.measurable
  have hFc : Continuous F := hfc.comp (branchPhase_continuous hd b)
  have hFL (z : Phase d) : |Real.log (F z)| ≤ C*(1+‖z‖) := by
    simpa only [F,Function.comp_apply,S,branchPhase_norm] using hFlog (S z)
  have hl := exact_endpoint_specificEntropy_tendsto hd hs hsd hgp hgc.continuous hgK hgE hqp hqc hqK
    hFF hFc (fun z => hfp (S z)) hC hFL hWE hLog
  have hFS : F ∘ S = f := by
    funext z
    change f (S (S z)) = f z
    have h := S.symm_apply_apply z
    change (branchPhase hd b).symm (S z) = z at h
    rw [branchPhase_symm] at h
    exact congrArg f h
  have hfMap (N : ℕ) : (prodLaw F N).map (branchConfig hd b N) = prodLaw f N :=
    (branchConfig_prodLaw hd b N hFF hFc.measurable).trans (congrArg (fun p => prodLaw p N) hFS)
  have hEq (N : ℕ) : klDiv (A.positiveEndLaw (w,b) N) (prodLaw f N) =
      klDiv ((prodLaw g N).map (endFlow d N s t)) (prodLaw F N) := by
    have := LaneE.prodLaw_isProbabilityMeasure hgp N
    have := LaneE.prodLaw_isProbabilityMeasure hFF N
    rw [← hfMap]
    exact klDiv_map_measEquiv (branchConfig hd b N) _ _
  have hlim : klDiv (densMeas q) (densMeas F) = klDiv (densMeas r) (densMeas f) := by
    have := LaneE.densMeas_isProbabilityMeasure hqp
    have := LaneE.densMeas_isProbabilityMeasure hFF
    rw [← klDiv_map_measEquiv S,branchPhase_densMeas hd b hqc.measurable,
      branchPhase_densMeas hd b hFc.measurable,← hrEq,hFS]
  simpa only [hEq,hlim] using hl

end KineticRiesz.Impl.LaneH.SlowUltra
