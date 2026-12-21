module
public import KineticRiesz.Impl.LaneH.SlowUltra.TVTest
public import KineticRiesz.Impl.LaneH.SlowUltra.WeakEndpoints
public import KineticRiesz.Impl.LaneH.SlowUltra.StageJointLaw

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz
open KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal
variable {d N : ℕ}

theorem margLE_one_eval (i : 1 ≤ N) (Q : Measure (Config d N)) :
    (margLE 1 i Q).map (Function.eval 0) = Q.map (fun Z => Z ⟨0,i⟩) := by
  have hm : Measurable (fun (Z : Config d N) (j : Fin 1) => Z (Fin.castLE i j)) :=
    measurable_pi_iff.2 (fun _ => measurable_pi_apply _)
  unfold margLE
  rw [Measure.map_map (measurable_pi_apply _) hm]
  rfl

theorem firstEndpointLaw_tv_tendsto_of_block {s t : ℝ} (_hs : 0 < s) (_hsd : s < d)
    {g q : Phase d → ℝ} (hg : IsProbDensity g) (hq : IsProbDensity q)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : 1 ≤ N,
      etvDist (margLE 1 hk ((prodLaw g N).map (endFlow d N s t))) (prodLaw q 1) ≤ ε) :
    Tendsto (fun N => etvDist (firstEndpointLaw s t g N) (densMeas q)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds ENNReal.zero_ne_top]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1,h ε hε] with N hN hB
  let P := (prodLaw g N).map (endFlow d N s t)
  have hP : IsProbabilityMeasure (prodLaw g N) := LaneE.prodLaw_isProbabilityMeasure hg N
  have hQ : IsProbabilityMeasure (prodLaw q 1) := LaneE.prodLaw_isProbabilityMeasure hq 1
  have hfin : IsFiniteMeasure (margLE 1 hN P) := by
    unfold margLE P
    infer_instance
  have hm : Measurable (Function.eval (0 : Fin 1) : Config d 1 → Phase d) := measurable_pi_apply _
  have he : (prodLaw q 1).map (Function.eval 0) = densMeas q := prodLaw_eval 1 0 hq
  have hEval := etvDist_map_contract (μ := margLE 1 hN P) (ν := prodLaw q 1) hm
  rw [margLE_one_eval,he] at hEval
  have hf : firstEndpointLaw s t g N = P.map (fun Z => Z ⟨0,hN⟩) := by
    have hN' : 0 < N := hN
    simp [firstEndpointLaw,hN',P]
  simpa only [hf,zero_tsub,zero_add,mem_Icc,zero_le,true_and] using hEval.trans (hB hN)

theorem firstEndpoint_bounded_of_block {s t : ℝ} (hs : 0 < s) (hsd : s < d)
    {g q : Phase d → ℝ} (hg : IsProbDensity g) (hq : IsProbDensity q)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : 1 ≤ N,
      etvDist (margLE 1 hk ((prodLaw g N).map (endFlow d N s t))) (prodLaw q 1) ≤ ε)
    {ψ : Phase d → ℝ} (hψm : Measurable ψ) {M : ℝ} (hM : 0 ≤ M) (hψ : ∀ z, ‖ψ z‖ ≤ M) :
    Tendsto (fun N => ∫ z, ψ z ∂firstEndpointLaw s t g N) atTop (𝓝 (∫ z, ψ z ∂densMeas q)) := by
  have hM' : ∀ N, IsProbabilityMeasure (firstEndpointLaw s t g N) := firstEndpointLaw_probability hs hsd hg
  have hQ : IsProbabilityMeasure (densMeas q) := LaneE.densMeas_isProbabilityMeasure hq
  have hB (N : ℕ) : ‖(∫ z, ψ z ∂firstEndpointLaw s t g N) - ∫ z, ψ z ∂densMeas q‖ ≤
      M*(etvDist (firstEndpointLaw s t g N) (densMeas q)).toReal := by
    rw [Real.norm_eq_abs]
    exact bounded_integral_etvDist _ _ hψm hM hψ
  have hL := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (firstEndpointLaw_tv_tendsto_of_block hs hsd hg hq h)
  have hL' : Tendsto (fun N => M*(etvDist (firstEndpointLaw s t g N) (densMeas q)).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,mul_zero,Function.comp_apply] using hL.const_mul M
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hB hL')

theorem conditioned_endpoint_mean_tendsto {s t : ℝ} (hs : 0 < s) (hsd : s < d)
    {g q : Phase d → ℝ} (hg : IsProbDensity g) (hq : IsProbDensity q)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : 1 ≤ N,
      etvDist (margLE 1 hk ((prodLaw g N).map (endFlow d N s t))) (prodLaw q 1) ≤ ε)
    {G : (N : ℕ) → Set (Config d N)} (hG : ∀ N, MeasurableSet (G N))
    (hCond : Tendsto (fun N => prodLaw g N (G N)) atTop (𝓝 1))
    {ψ : Phase d → ℝ} (hψm : Measurable ψ) {M : ℝ} (hM : 0 ≤ M) (hψ : ∀ z, ‖ψ z‖ ≤ M) :
    Tendsto (fun N => if hn : 0 < N then
        ∫ Z, ψ (endFlow d N s t Z ⟨0,hn⟩) ∂ProbabilityTheory.cond (prodLaw g N) (G N) else 0)
      atTop (𝓝 (∫ z, ψ z ∂densMeas q)) := by
  let a := fun N => if hn : 0 < N then
      ∫ Z, ψ (endFlow d N s t Z ⟨0,hn⟩) ∂ProbabilityTheory.cond (prodLaw g N) (G N) else 0
  let b := fun N => ∫ z, ψ z ∂firstEndpointLaw s t g N
  let p := fun N => (prodLaw g N).real (G N)
  have hP (N : ℕ) : IsProbabilityMeasure (prodLaw g N) := LaneE.prodLaw_isProbabilityMeasure hg N
  have hp : Tendsto p atTop (𝓝 1) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hCond
    change Tendsto p atTop (𝓝 ((1 : ℝ≥0∞).toReal)) at ht
    simpa only [ENNReal.toReal_one] using ht
  have hl : Tendsto (fun N => 2*M*(1-p N)) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using ((tendsto_const_nhds (x:= (1:ℝ))).sub hp).const_mul (2*M)
  have hSmall : Tendsto (fun N => a N-b N) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hl
    filter_upwards [eventually_gt_atTop 0,hCond.eventually (eventually_gt_nhds (show (0:ℝ≥0∞) < 1 by simp))]
      with N hn hPG
    have hY : Measurable (endFlow d N s t) := endFlow_measurable (Or.inl ⟨hs,hsd⟩) t
    have hZ : Measurable (fun Z : Config d N => Z ⟨0,hn⟩) := measurable_pi_apply _
    have hφm : Measurable (fun Z : Config d N => ψ (endFlow d N s t Z ⟨0,hn⟩)) :=
      hψm.comp (hZ.comp hY)
    have hb : b N = ∫ Z, ψ (endFlow d N s t Z ⟨0,hn⟩) ∂prodLaw g N := by
      dsimp only [b,firstEndpointLaw]
      rw [dite_eq_left hn,Measure.map_map hZ hY,
        integral_map (hZ.comp hY).aemeasurable hψm.aestronglyMeasurable]
      rfl
    rw [Real.norm_eq_abs,hb]
    simpa only [a,dite_eq_left hn] using
      conditional_expectation_bounded_error (prodLaw g N) (hG N) hPG.ne' hφm hM (fun Z => hψ _)
  have hSum := hSmall.add (firstEndpoint_bounded_of_block hs hsd hg hq h hψm hM hψ)
  change Tendsto (fun N => a N - b N + b N) atTop _ at hSum
  simpa only [sub_add_cancel,zero_add] using hSum

end KineticRiesz.Impl.LaneH.SlowUltra
