module
public import KineticRiesz.Impl.LaneH.SlowUltra.ConditionedLimits
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactControlledSetup
public import KineticRiesz.Impl.LaneH.SlowUltra.BranchPhase

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneH KineticRiesz.Impl.LaneD
open KineticRiesz.Impl.LaneH
open scoped ENNReal ContDiff BoundedContinuousFunction
variable {d : ℕ}

def CompactStage.condEndLaw {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ} {k : ℕ} {ε : ℝ}
    (A : CompactStage hd s f G₀ k ε) (hs : 0 < s) (hsd : s < d)
    (w : PacketParams d A.L × Bool) (N : ℕ) : Measure (Config d N) :=
  conditionedTransformedLaw (t := branchTime A.h w.2) hs hsd (branchPhase hd w.2) (gZero G₀ A.ℓ w.1)
    f A.jointEvent N

/-- Specific entropy of the actual jointly conditioned, unshifted endpoints.
Both branches use the same central event, and no center is discarded from
the prior as a result of its individual conditional probability. -/
theorem CompactStage.ae_condEnd_entropy_limit {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ} {k : ℕ} {ε : ℝ}
    (A : CompactStage hd s f G₀ k ε) (hMain : ThmMainAt d) (hs : 0 < s) (hr : EqRange d s)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀)
    (hf : IsProbDensity f) (hfc : Continuous f) :
    ∀ᵐ w ∂(A.π.prod fairBool),
      Tendsto (fun N : ℕ => (N:ℝ≥0∞)⁻¹ * klDiv (A.condEndLaw hs (by linarith [eqRange_subcritical hr]) w N)
        (prodLaw f N)) atTop (𝓝 (klDiv (densMeas (gBr hd A.sol A.h w)) (densMeas f))) := by
  have hsd : s < d := by linarith [eqRange_subcritical hr]
  have := A.hπ
  apply ae_prodBool
  filter_upwards [A.hsol,A.hKs,A.ae_jointEvent_survival hMain hs hr hG hGK hGP] with w hw hK hBad
  intro b
  let g := gZero G₀ A.ℓ w
  let t := branchTime A.h b
  let q := A.sol w t
  let r := gBr hd A.sol A.h (w,b)
  have hgp : IsProbDensity g := G4b.isProbDensity_gZero A.hL hGP A.hℓ w
  obtain ⟨hgc,hgK⟩ := g4b_gZero_reg ⟨hG,hGK⟩ A.hℓ w
  have ht : t ∈ ({-A.h,A.h} : Set ℝ) := by cases b <;> simp [t,branchTime]
  have ht' : t ∈ Icc (-A.h) A.h := by
    cases b
    · change -A.h ∈ Icc (-A.h) A.h
      exact ⟨le_rfl,by linarith [A.hpos]⟩
    · change A.h ∈ Icc (-A.h) A.h
      exact ⟨by linarith [A.hpos],le_rfl⟩
  have hqc := (SpatialDecay.contDiff_slice ht' hw.1.smooth).continuous
  have hqp : IsProbDensity q := smooth_slice_probability (Or.inl ⟨hs,hsd⟩) hgp (by linarith [A.hpos])
    (neg_nonpos.mpr A.hpos.le) A.hpos.le hw.1 t ht'
  have hrEq : r = q ∘ branchPhase hd b := branch_density_eq hd A.sol A.h w b
  have hrp : IsProbDensity r := hrEq ▸ branchPhase_density_prob hd b hqp hqc.measurable
  have hrc : Continuous r := hrEq ▸ hqc.comp (branchPhase_continuous hd b)
  have hPush : (densMeas q).map (branchPhase hd b) = densMeas r :=
    (branchPhase_densMeas hd b hqc.measurable).trans (congrArg densMeas hrEq.symm)
  have hLog : (∫ z, Real.log (r z) ∂densMeas r) = ∫ z, Real.log (g z) ∂densMeas g := by
    rw [hrEq,branchPhase_log_integral hd b hqc.measurable]
    cases b
    · exact continuum_log_const_bwd hs hsd A.hpos hgp hgc.continuous.measurable hw.1
    · exact continuum_log_const_fwd hs hsd A.hpos hgp hgc.continuous.measurable
        (LocalCont.sol_mono hw.1 (neg_nonpos.mpr A.hpos.le) le_rfl) ⟨A.hpos.le,le_rfl⟩
  have hTV := (endpoints_strong_of_l233 hd hMain hs hr A.hpos hgp hgc hgK hw.1 t ht).2 1 le_rfl
  have hP (N : ℕ) : IsProbabilityMeasure (prodLaw g N) := LaneE.prodLaw_isProbabilityMeasure hgp N
  have hCond : Tendsto (fun N => prodLaw g N (A.jointEvent N)) atTop (𝓝 1) := by
    have hEq (N : ℕ) : prodLaw g N (A.jointEvent N) = 1 - prodLaw g N (A.jointEvent N)ᶜ := by
      have hc := measure_compl (μ := prodLaw g N) (A.jointEvent_measurable hs hsd N).compl (measure_ne_top _ _)
      rw [compl_compl,measure_univ] at hc
      exact hc
    simp_rw [hEq]
    simpa only [tsub_zero] using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hBad
      (Or.inl ENNReal.one_ne_top)
  have hrK : tsupport r ⊆ A.K := by
    cases b
    · exact hK.1
    · exact hK.2
  have hEK (N : ℕ) (Z : Config d N) (hZ : Z ∈ A.jointEvent N) (i : Fin N) :
      branchPhase hd b (endFlow d N s t Z i) ∈ A.K := by
    cases b
    · exact hZ.1 i
    · rw [branchPhase_apply]
      exact hZ.2 i
  exact conditioned_transformed_specificEntropy_tendsto hs hsd (branchPhase hd b) (branchPhase_mp hd b)
    hgp hgc.continuous hgK hqp hrp hrc hf hfc hPush hLog hTV (A.jointEvent_measurable hs hsd)
    (fun _ => A.jointEvent_perm hs hsd) hCond A.hK (fun z hz => A.hKp hz) hrK hEK

end KineticRiesz.Impl.LaneH.SlowUltra
