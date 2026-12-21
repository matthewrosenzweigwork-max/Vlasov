module
public import KineticRiesz.Impl.LaneH.SlowUltra.ContinuumEntropy
public import KineticRiesz.Impl.LaneH.SlowUltra.WeakEndpoints
public import KineticRiesz.Impl.LaneH.SlowUltra.MomentWeak

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz InformationTheory
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal ContDiff BoundedContinuousFunction
variable {d N : ℕ}

theorem compact_densMeas_second_moment {g : Phase d → ℝ} (hgc : Continuous g) (hK : HasCompactSupport g)
    (hg : ∀ z, 0 ≤ g z) : Integrable (fun z : Phase d => ‖z‖^2) (densMeas g) :=
  compact_densMeas_integrable hgc hK hg (measurable_norm.pow_const _) (hgc.mul (continuous_norm.pow 2))

theorem firstEndpoint_second_moment_and_uniform (hd : 2 ≤ d) {s t : ℝ} (hs : 0 < s) (hsd : s < d)
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgc : Continuous g) (hK : HasCompactSupport g)
    (hgE : VlasovEnergyFinite s g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N,
      Integrable (fun z : Phase d => ‖z‖^2) (firstEndpointLaw s t g N) ∧
      (∫ z, ‖z‖^2 ∂firstEndpointLaw s t g N) ≤ B := by
  have hgI := compact_densMeas_second_moment hgc hK hg.1
  have hIX : Integrable (fun z : Phase d => ‖z.1‖^2) (densMeas g) :=
    compact_densMeas_integrable hgc hK hg.1 (measurable_fst.norm.pow_const _)
      (hgc.mul ((continuous_norm.comp continuous_fst).pow 2))
  let a := ∫ z, ‖z‖^2 ∂densMeas g
  let b := 2*(∫ z, ‖z.1‖^2 ∂densMeas g)+(4*t^2+2)*vlasovEnergy s g
  refine ⟨max a b,(integral_nonneg (fun _ => sq_nonneg _)).trans (le_max_left _ _),fun N => ?_⟩
  unfold firstEndpointLaw
  split
  next h =>
    rw [funext (endFlow_eq_exactFlowAt hs.le (abs_nonneg t) (mem_endFlow_window t) (d := d) (N := N))]
    obtain ⟨hi,hM⟩ := exact_endpoint_second_moment hd hs hsd (abs_nonneg t) (mem_endFlow_window t)
      hg hgc.measurable hgE hIX (⟨0,h⟩ : Fin N)
    exact ⟨hi,hM.trans (le_max_right _ _)⟩
  next => exact ⟨hgI,le_max_left _ _⟩

theorem log_firstEndpoint_integrable (hd : 2 ≤ d) {s t : ℝ} (hs : 0 < s) (hsd : s < d)
    {g f : Phase d → ℝ} (hg : IsProbDensity g) (hgc : Continuous g) (hK : HasCompactSupport g)
    (hgE : VlasovEnergyFinite s g) (hfc : Continuous f) (hfp : ∀ z, 0 < f z)
    {C : ℝ} (hC : 0 ≤ C) (hfl : ∀ z, |Real.log (f z)| ≤ C*(1+‖z‖)) (i : Fin N) :
    Integrable (fun z => Real.log (f z)) (((prodLaw g N).map (endFlow d N s t)).map (fun Z => Z i)) := by
  let M := ((prodLaw g N).map (endFlow d N s t)).map (fun Z => Z i)
  have hN := Nat.zero_lt_of_lt i.2
  have hP : IsProbabilityMeasure (prodLaw g N) := LaneE.prodLaw_isProbabilityMeasure hg N
  have hY : Measurable (endFlow d N s t) := endFlow_measurable (Or.inl ⟨hs,hsd⟩) t
  have hQ : IsProbabilityMeasure ((prodLaw g N).map (endFlow d N s t)) :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hM : IsProbabilityMeasure M :=
    ⟨by
      change (((prodLaw g N).map (endFlow d N s t)).map (fun Z => Z i)) univ = 1
      rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hIX : Integrable (fun z : Phase d => ‖z.1‖^2) (densMeas g) :=
    compact_densMeas_integrable hgc hK hg.1 (measurable_fst.norm.pow_const _)
      (hgc.mul ((continuous_norm.comp continuous_fst).pow 2))
  have hI : Integrable (fun z : Phase d => ‖z‖^2) M := by
    unfold M
    rw [funext (endFlow_eq_exactFlowAt hs.le (abs_nonneg t) (mem_endFlow_window t) (d := d) (N := N))]
    exact (exact_endpoint_second_moment hd hs hsd (abs_nonneg t) (mem_endFlow_window t) hg
      hgc.measurable hgE hIX i).1
  exact linearGrowth_integrable M hC (hfc.log (fun z => (hfp z).ne')) hfl hI

/-- Conditional specific-entropy limit for an unconditioned physical endpoint.
The separately established continuum identity equates the central differential
entropy to that of the true limiting continuum endpoint. -/
theorem exact_endpoint_specificEntropy_tendsto (hd : 2 ≤ d) {s t : ℝ} (hs : 0 < s) (hsd : s < d)
    {g q f : Phase d → ℝ} (hg : IsProbDensity g) (hgc : Continuous g) (hK : HasCompactSupport g)
    (hgE : VlasovEnergyFinite s g) (hq : IsProbDensity q) (hqc : Continuous q) (hqK : HasCompactSupport q)
    (hf : IsProbDensity f) (hfc : Continuous f) (hfp : ∀ z, 0 < f z)
    {C : ℝ} (hC : 0 ≤ C) (hfl : ∀ z, |Real.log (f z)| ≤ C*(1+‖z‖))
    (hWE : ∀ ψ : Phase d →ᵇ ℝ,
      Tendsto (fun N => ∫ z, ψ z ∂firstEndpointLaw s t g N) atTop (𝓝 (∫ z, ψ z ∂densMeas q)))
    (hLiouville : (∫ z, Real.log (g z) ∂densMeas g) = ∫ z, Real.log (q z) ∂densMeas q) :
    Tendsto (fun N : ℕ => (N:ℝ≥0∞)⁻¹ * klDiv ((prodLaw g N).map (endFlow d N s t)) (prodLaw f N))
      atTop (𝓝 (klDiv (densMeas q) (densMeas f))) := by
  let I := ∫ z, Real.log (g z) ∂densMeas g
  let J := fun N => ∫ z, Real.log (f z) ∂firstEndpointLaw s t g N
  let J₀ := ∫ z, Real.log (f z) ∂densMeas q
  have hNprob (N : ℕ) : IsProbabilityMeasure (firstEndpointLaw s t g N) := firstEndpointLaw_probability hs hsd hg N
  have hQ : IsProbabilityMeasure (densMeas q) := LaneE.densMeas_isProbabilityMeasure hq
  have hF : IsProbabilityMeasure (densMeas f) := LaneE.densMeas_isProbabilityMeasure hf
  have hlogc := hfc.log (fun z => (hfp z).ne')
  obtain ⟨B,hB,hBi⟩ := firstEndpoint_second_moment_and_uniform hd hs hsd hg hgc hK hgE
  have hqi := compact_densMeas_second_moment hqc hqK hq.1
  let B' := max B (∫ z, ‖z‖^2 ∂densMeas q)
  have hJ : Tendsto J atTop (𝓝 J₀) :=
    narrow_linearGrowth hWE hC (hB.trans (le_max_left _ _)) hlogc hfl
      (fun N => (hBi N).1) hqi (fun N => (hBi N).2.trans (le_max_left _ _)) (le_max_right _ _)
  have hD : klDiv (densMeas q) (densMeas f) = ENNReal.ofReal (I-J₀) := by
    rw [klDiv_withDensity_log_difference (μ := densMeas q) (ν := densMeas f) hqc.measurable hfc.measurable hq.1 hfp rfl rfl
      (compact_densMeas_log_integrable hqc hqK hq.1) (linearGrowth_integrable _ hC hlogc hfl hqi)]
    rw [show I = _ from hLiouville]
  rw [hD]
  have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := I)).sub hJ)
  refine h.congr' ((eventually_gt_atTop (0:ℕ)).mono fun N hN => ?_)
  have he := endpoint_product_entropy (t := t) hs hsd hg hgc.measurable hf hfc.measurable hfp (⟨0,hN⟩ : Fin N)
    (compact_densMeas_log_integrable hgc hK hg.1)
    (fun i => log_firstEndpoint_integrable hd hs hsd hg hgc hK hgE hfc hfp hC hfl i)
  have hEq : firstEndpointLaw s t g N = ((prodLaw g N).map (endFlow d N s t)).map (fun Z => Z ⟨0,hN⟩) := by
    simp only [firstEndpointLaw,dite_eq_left hN]
  change ENNReal.ofReal (I-J N) = (N:ℝ≥0∞)⁻¹ * klDiv ((prodLaw g N).map (endFlow d N s t)) (prodLaw f N)
  rw [he,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _),one_mul]
  rw [show J N = _ from congrArg (fun Q => ∫ z, Real.log (f z) ∂Q) hEq]

end KineticRiesz.Impl.LaneH.SlowUltra
