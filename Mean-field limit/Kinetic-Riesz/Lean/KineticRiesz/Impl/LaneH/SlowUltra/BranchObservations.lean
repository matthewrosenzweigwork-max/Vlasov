module
public import KineticRiesz.Impl.LaneH.SlowUltra.EqRangeBranch
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveBranch

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.Impl.LaneD
open KineticRiesz.Impl.LaneH
open scoped ENNReal ContDiff BoundedContinuousFunction
variable {d : ℕ}

theorem CompactStage.ae_positiveEnd_first_tendsto {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hs : 0 < s) (hsd : s < d) (hPOC : CompactPOC d s)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀) :
    ∀ᵐ w ∂(A.π.prod fairBool), ∀ ψ : Phase d →ᵇ ℝ,
      Tendsto (fun N => if hN : 0 < N then
        ∫ z, ψ z ∂(A.positiveEndLaw w N).map (Function.eval ⟨0,hN⟩) else 0)
        atTop (𝓝 (∫ z, ψ z ∂densMeas (gBr hd A.sol A.h w))) := by
  have := A.hπ
  apply ae_prodBool
  filter_upwards [A.hsol] with w hw
  intro b ψ
  let g := gZero G₀ A.ℓ w
  let t := branchTime A.h b
  let q := A.sol w t
  let S := branchPhase hd b
  let C : C(Phase d,Phase d) := ⟨S,branchPhase_continuous hd b⟩
  have hgp : IsProbDensity g := G4b.isProbDensity_gZero A.hL hGP A.hℓ w
  obtain ⟨hgc,hgK⟩ := g4b_gZero_reg ⟨hG,hGK⟩ A.hℓ w
  have ht : t ∈ Icc (-A.h) A.h := by
    cases b
    · change -A.h ∈ Icc (-A.h) A.h
      exact ⟨le_rfl,by linarith [A.hpos]⟩
    · change A.h ∈ Icc (-A.h) A.h
      exact ⟨by linarith [A.hpos],le_rfl⟩
  have hqc := (SpatialDecay.contDiff_slice ht hw.1.smooth).continuous
  have hh : Tendsto (fun N => ∫ z, ψ (S z) ∂firstEndpointLaw s t g N) atTop
      (𝓝 (∫ z, ψ (S z) ∂densMeas q)) := by
    cases b
    · exact firstEndpointLaw_compact_backward hd hs hsd A.hpos hPOC hgp hgc hgK hw.1 (ψ.compContinuous C)
    · exact firstEndpointLaw_compact_forward hd hs hsd A.hpos hPOC hgp hgc hgK
        (LocalCont.sol_mono hw.1 (neg_nonpos.mpr A.hpos.le) le_rfl) (ψ.compContinuous C)
  rw [branch_density_eq,← branchPhase_densMeas hd b hqc.measurable]
  rw [integral_map (branchPhase hd b).measurable.aemeasurable ψ.continuous.aestronglyMeasurable]
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  let i : Fin N := ⟨0,hN⟩
  have hi : Measurable (Function.eval i : Config d N → Phase d) := measurable_pi_apply i
  have hΦ : Measurable (endFlow d N s t) := endFlow_measurable (Or.inl ⟨hs,hsd⟩) t
  have hB : Measurable (branchConfig hd b N) := (branchConfig hd b N).measurable
  rw [dite_eq_left hN]
  change (∫ z, ψ (S z) ∂firstEndpointLaw s t g N) =
    ∫ z, ψ z ∂((((prodLaw g N).map (endFlow d N s t)).map (branchConfig hd b N)).map (Function.eval i))
  rw [Measure.map_map hi hB,show (Function.eval i : Config d N → Phase d) ∘ branchConfig hd b N =
      S ∘ Function.eval i from rfl,← Measure.map_map S.measurable hi,
    integral_map S.measurable.aemeasurable ψ.continuous.aestronglyMeasurable,
    firstEndpointLaw,dite_eq_left hN]

theorem CompactStage.ae_condEnd_first_tendsto {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε)
    (hMain : ThmMainAt d) (hs : 0 < s) (hr : EqRange d s)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀) :
    ∀ᵐ w ∂(A.π.prod fairBool), ∀ ψ : Phase d →ᵇ ℝ,
      Tendsto (fun N => if hN : 0 < N then
        ∫ z, ψ z ∂(A.condEndLaw hs (by linarith [eqRange_subcritical hr]) w N).map (Function.eval ⟨0,hN⟩) else 0)
        atTop (𝓝 (∫ z, ψ z ∂densMeas (gBr hd A.sol A.h w))) := by
  have hsd : s < d := by linarith [eqRange_subcritical hr]
  have := A.hπ
  apply ae_prodBool
  filter_upwards [A.hsol,A.ae_jointEvent_survival hMain hs hr hG hGK hGP] with w hw hBad
  intro b ψ
  let g := gZero G₀ A.ℓ w
  let t := branchTime A.h b
  let q := A.sol w t
  let S := branchPhase hd b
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
  have hψm : Measurable (fun z => ψ (S z)) := ψ.continuous.measurable.comp S.measurable
  have hh := conditioned_endpoint_mean_tendsto (t:=t) hs hsd hgp hqp hTV
    (A.jointEvent_measurable hs hsd) hCond hψm (norm_nonneg ψ) (fun z => ψ.norm_coe_le_norm (S z))
  rw [branch_density_eq,← branchPhase_densMeas hd b hqc.measurable]
  rw [integral_map S.measurable.aemeasurable ψ.continuous.aestronglyMeasurable]
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hCond.eventually (eventually_gt_nhds (show (0:ℝ≥0∞)<1 by simp))]
     with N hN hp
  let i : Fin N := ⟨0,hN⟩
  let E : Config d N ≃ᵐ Config d N := (endFlowEquiv hs hsd t).trans (branchConfig hd b N)
  have hI : Measurable (Function.eval i : Config d N → Phase d) := measurable_pi_apply i
  rw [dite_eq_left hN,dite_eq_left hN]
  have hu : A.condEndLaw hs hsd (w,b) N = (ProbabilityTheory.cond (prodLaw g N) (A.jointEvent N)).map E := by
    unfold CompactStage.condEndLaw conditionedTransformedLaw
    rw [ite_eq_right hp.ne']
    rfl
  rw [hu,Measure.map_map hI E.measurable,
    integral_map (hI.comp E.measurable).aemeasurable ψ.continuous.aestronglyMeasurable]
  rfl

end KineticRiesz.Impl.LaneH.SlowUltra
