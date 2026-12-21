module
public import KineticRiesz.Pro.CorEqualCommonRows
public import KineticRiesz.Pro.ThMainEmpirical
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.EqualGrid
open MeasureTheory Set Filter Topology Metric InformationTheory
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Pro.ThMain KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassPathMeas
variable {d q k : ℕ} {hq : 2*q ≤ d} {s T : ℝ} {f : Phase d → ℝ}
variable {Φ : ℝ → Phase d → Phase d} {I : ℕ → ℕ}


variable {γ : Phase d → Trace d T}

theorem labels_along (hI : Tendsto I atTop atTop) (hs : 0 ≤ s) (hγ : Measurable γ)
    (Q : (n : ℕ) → Measure (Config d (I n))) [∀ n, IsProbabilityMeasure (Q n)]
    (hsym : ∀ n, IsSymmetric (Q n)) (hf : IsProbDensity f) (hi : InitAlong I f Q)
    (hr : Tendsto (fun n => risk s γ (Q n)) atTop (𝓝 0)) :
    FixedLabelsLaw I (fun _ => odeField s 1) T Q (densMeas f) γ := by
  classical
  intro k hk
  let X (n : ℕ) (h : k ≤ I n) (Z : Config d (I n)) : Fin k → Trace d T :=
    fun i => pathOf (odeField s 1) T Z (Fin.castLE h i)
  let Y : Config d k → (Fin k → Trace d T) := fun z i => γ (z i)
  have hm (n : ℕ) (h : k ≤ I n) : Measurable (X n h) :=
    Measurable.of_eval fun i => trace_meas hs T _
  have hym : Measurable Y := Measurable.of_eval fun i => hγ.comp (measurable_pi_apply _)
  have := restore_densMeas_isProb hf
  have : IsProbabilityMeasure (prodLaw f k) := by unfold prodLaw; infer_instance
  let μ : ProbabilityMeasure (Fin k → Trace d T) :=
    ⟨(prodLaw f k).map Y,(Measure.isProbabilityMeasure_map_iff hym.aemeasurable).2 inferInstance⟩
  let XP (n : ℕ) (h : k ≤ I n) : ProbabilityMeasure (Fin k → Trace d T) :=
    ⟨(Q n).map (X n h),(Measure.isProbabilityMeasure_map_iff (hm n h).aemeasurable).2 inferInstance⟩
  let Xs (n : ℕ) : ProbabilityMeasure (Fin k → Trace d T) :=
    if h : k ≤ I n then XP n h else μ
  have hXs (n : ℕ) (hn : k ≤ I n) :
      (Xs n : Measure (Fin k → Trace d T)) = (Q n).map (X n hn) := by
    have hraw : Xs n = XP n hn :=
      dite_eq_left (t := XP n) (e := fun _ => μ) hn
    exact congrArg (fun A : ProbabilityMeasure (Fin k → Trace d T) =>
      (A : Measure (Fin k → Trace d T))) hraw
  let Zs (n : ℕ) : Measure (Config d k) := if h : k ≤ I n then margLE k h (Q n) else prodLaw f k
  letI (n : ℕ) : IsProbabilityMeasure (Zs n) := by
    unfold Zs
    split
    · unfold margLE
      exact (Measure.isProbabilityMeasure_map_iff
         (Measurable.of_eval (fun _ => measurable_pi_apply _)).aemeasurable).2 inferInstance
    · infer_instance
  have hkl : Tendsto (fun n => klDiv (Zs n) (prodLaw f k)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    filter_upwards [hI.eventually (eventually_ge_atTop k),hi.2 k hk ε hε] with n hn hcn
    simpa only [Zs,dif_pos hn] using hcn hn
  have hμ : Tendsto Xs atTop (𝓝 μ) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.2
    rintro g ⟨C,hC⟩ ⟨L,hL⟩
    have htest := kl_test Zs (prodLaw f k) hkl (hL.continuous.measurable.comp hym) (C+‖g 0‖)
      (fun z => by
        rw [← Real.norm_eq_abs]
        refine (norm_le_norm_sub_add _ (g 0)).trans (add_le_add_left ?_ _)
        rw [← dist_eq_norm]
        exact hC _ _)
    have hdiff : Tendsto (fun n => (∫ x, g x ∂(Xs n)) - ∫ z, (g ∘ Y) z ∂Zs n) atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun n => max C (L:ℝ)*(k*risk s γ (Q n))) atTop (𝓝 0) by
          simpa using (hr.const_mul (k:ℝ)).const_mul (max C (L:ℝ)))
        (Eventually.of_forall fun _ => dist_nonneg) ?_
      filter_upwards [hI.eventually (eventually_ge_atTop k)] with n hn
      rw [hXs n hn]
      simp only [Zs,dif_pos hn]
      rw [Real.dist_eq,sub_zero,integral_map (hm n hn).aemeasurable
        hL.continuous.measurable.aestronglyMeasurable,margLE,
        integral_map (show Measurable (fun Z : Config d (I n) => fun i : Fin k => Z (Fin.castLE hn i))
          from Measurable.of_eval fun i => measurable_pi_apply _).aemeasurable
        (hL.continuous.measurable.comp hym).aestronglyMeasurable]
      exact label_err hs hγ (hsym n) hn g C hC hL
    change Tendsto _ _ (𝓝 (∫ x, g x ∂(prodLaw f k).map Y))
    rw [integral_map hym.aemeasurable hL.continuous.measurable.aestronglyMeasurable]
    simpa only [sub_add_cancel,zero_add,Function.comp_apply] using hdiff.add htest
  intro g ε hε
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ g
  filter_upwards [hI.eventually (eventually_ge_atTop k),
    (Metric.tendsto_nhds.1 htest) ε hε] with n hn hl
  intro hkN
  have hbound := hl
  rw [hXs n hn] at hbound
  change dist (∫ x, g x ∂(Q n).map (X n hn)) (∫ x, g x ∂(prodLaw f k).map Y) < ε at hbound
  rw [Real.dist_eq,integral_map (hm n hn).aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_map hym.aemeasurable g.continuous.measurable.aestronglyMeasurable] at hbound
  exact hbound.le

theorem empirical_of_labels_along (hI : Tendsto I atTop atTop) (hs : 0 ≤ s) (hγ : Measurable γ)
    (Q : (n : ℕ) → Measure (Config d (I n))) [∀ n, IsProbabilityMeasure (Q n)]
    (hsym : ∀ n, IsSymmetric (Q n)) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    (h : FixedLabelsLaw I (fun _ => odeField s 1) T Q μ γ) :
    EqPaths I (fun _ => odeField s 1) T Q μ γ := by
  intro φ ε hε
  let c := ∫ z, φ (γ z) ∂μ
  let g := fun p : Trace d T => φ p - c
  let B := ‖φ‖ + |c|
  have hg : Measurable g := φ.continuous.measurable.sub measurable_const

  have hb (p) : |g p| ≤ B :=
    (abs_sub _ _).trans (add_le_add_left (φ.norm_coe_le_norm p) _)
  let ψ : BoundedContinuousFunction (Fin 2 → Trace d T) ℝ :=
    { toFun := fun p => g (p 0) * g (p 1)
      continuous_toFun := by unfold g; fun_prop
      map_bounded' := by
        have hle (p : Fin 2 → Trace d T) : |g (p 0) * g (p 1)| ≤ B ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb (p 0)))
        exact ⟨B ^ 2 + B ^ 2, fun x y => by
          rw [Real.dist_eq]; exact (abs_sub _ _).trans (add_le_add (hle _) (hle _))⟩ }
  have hmean : (∫ z, g (γ z) ∂μ) = 0 := by
    have hi : Integrable (fun z => φ (γ z)) μ :=
      Integrable.of_bound (φ.continuous.measurable.comp hγ).aestronglyMeasurable _
        (ae_of_all _ fun z => φ.norm_coe_le_norm _)
    unfold g
    rw [integral_sub hi (integrable_const c), integral_const, probReal_univ, one_smul, sub_self]
  have hcov : (∫ z, ψ (fun i => γ (z i)) ∂(Measure.pi fun _ : Fin 2 => μ)) = 0 := by
    let f : Phase d × Phase d → ℝ := fun z => g (γ z.1) * g (γ z.2)
    have hf : Measurable f := ((hg.comp hγ).comp measurable_fst).mul
      ((hg.comp hγ).comp measurable_snd)
    have e : (∫ z, f z ∂μ.prod μ) = 0 := by
      rw [show f = (fun z => (g ∘ γ) z.1 * (g ∘ γ) z.2) from rfl,
        integral_prod_mul]
      simp [hmean]
    rw [← Impl.LaneF.restore_map_pair_pi μ (show (0:Fin 2) ≠ 1 by decide),
      integral_map (by fun_prop) hf.aestronglyMeasurable] at e
    exact e

  let E := fun n => {Z : Config d (I n) | ε <
    |(I n:ℝ)⁻¹ * ∑ i, φ (pathOf (odeField s 1) T Z i) - c|}
  suffices ht : Tendsto (fun n => (Q n).real (E n)) atTop (𝓝 0) by
    have he (n) : ENNReal.ofReal ((Q n).real (E n)) = Q n (E n) := ofReal_measureReal
    simpa only [he, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  let δ := η * ε ^ 2 / 2
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hI.eventually (eventually_ge_atTop 2), h 2 (by decide) ψ δ hδ,
    ((tendsto_const_div_atTop_nhds_zero_nat (B ^ 2)).comp hI).eventually_lt_const hδ]
    with n hn hn' hlim
  let X := fun i (Z : Config d (I n)) => g (pathOf (odeField s 1) T Z i)
  have hc (i j) (hij : i ≠ j) : (∫ z, X i z * X j z ∂Q n) ≤ δ := by
    specialize hn' hn
    rw [hcov, sub_zero] at hn'
    unfold X
    rw [symm_cov hs (hsym n) _ hg hn hij]
    exact (le_abs_self _).trans hn'
  obtain ⟨hi,hv⟩ := variance_bound (show 0 < I n by omega) X
    (fun i => hg.comp (trace_meas hs T i)) B (fun i z => hb _) δ hδ.le hc
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hi (ε ^ 2)
  have hn0 : (I n:ℝ) ≠ 0 := by exact_mod_cast (show I n ≠ 0 by omega)
  have e (Z) : (I n:ℝ)⁻¹ * ∑ i, X i Z =
      (I n:ℝ)⁻¹ * ∑ i, φ (pathOf (odeField s 1) T Z i) - c := by
    simp [X, g, Finset.sum_sub_distrib, mul_sub, inv_mul_cancel_left₀ hn0]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg ε)
  calc
    _ ≤ (Q n).real {Z | ε^2 ≤ ((I n:ℝ)⁻¹ * ∑ i, X i Z)^2} * ε^2 :=
      mul_le_mul_of_nonneg_right (measureReal_mono fun Z hz => by
        simp only [mem_ofPred_eq, e]
        rw [← sq_abs (_ - c)]
        exact pow_le_pow_left₀ hε.le (le_of_lt hz) _) (sq_nonneg _)
    _ ≤ B^2 / (I n : ℝ) + δ := by linarith only [hm,hv]
    _ < _ := by
      change B^2 / (I n : ℝ) < δ at hlim
      dsimp [δ] at hlim ⊢
      linarith only [hlim]

end KineticRiesz.Pro.EqualGrid
