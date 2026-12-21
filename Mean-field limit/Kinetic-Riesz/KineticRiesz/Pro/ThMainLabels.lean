module

public import KineticRiesz.Pro.ThMainPaths

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassPathMeas

variable {d N k : ℕ} {s T : ℝ}

open InformationTheory

theorem kl_test {α : Type*} [MeasurableSpace α] (P : ℕ → Measure α)
    [∀ n, IsProbabilityMeasure (P n)] (μ : Measure α) [IsProbabilityMeasure μ]
    (h : Tendsto (fun n => klDiv (P n) μ) atTop (𝓝 0)) {g : α → ℝ}
    (hgm : Measurable g) (C : ℝ) (hC : ∀ z, |g z| ≤ C) :
    Tendsto (fun n => ∫ z, g z ∂P n) atTop (𝓝 (∫ z, g z ∂μ)) := by
  have h' : Tendsto (fun n => ENNReal.ofReal (((∫ z, g z ∂P n) - ∫ z, g z ∂μ) ^ 2))
      atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => ENNReal.ofReal ((C - -C)^2 / 2) * klDiv (P n) μ) atTop (𝓝 0)
        by simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((C - -C)^2 / 2)) h (Or.inr ENNReal.ofReal_ne_top))
      (fun _ => zero_le) (fun n => Impl.LaneH.sq_integral_sub_le_klDiv
        hgm (fun x => abs_le.1 (hC x)))
  have h'' := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h').sqrt
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_zero,
    Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.dist_eq] using h''

theorem min_dist_pi {α : Type*} [PseudoMetricSpace α] (x y : Fin k → α) :
    min 1 (dist x y) ≤ ∑ i, min 1 (dist (x i) (y i)) := by
  let E := ∑ i, min 1 (dist (x i) (y i))
  by_cases he : 1 ≤ E
  · exact (min_le_left _ _).trans he
  have hnn (i : Fin k) : 0 ≤ min 1 (dist (x i) (y i)) := le_min zero_le_one dist_nonneg
  refine (min_le_right _ _).trans ((dist_pi_le_iff (Finset.sum_nonneg fun i _ => hnn i)).2 ?_)
  intro i
  exact (min_le_iff.1 (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))).resolve_left he

variable {γ : Phase d → Trace d T}

theorem label_err {P : Measure (Config d N)} [IsProbabilityMeasure P]
    (hs : 0 ≤ s) (hγ : Measurable γ) (hsym : IsSymmetric P) (hk : k ≤ N)
    (g : (Fin k → Trace d T) → ℝ) (C : ℝ) (hC : ∀ x y, dist (g x) (g y) ≤ C)
    {L : ℝ≥0} (hL : LipschitzWith L g) :
    |(∫ Z, g (fun i => pathOf (odeField s 1) T Z (Fin.castLE hk i)) ∂P)
       - ∫ Z, g (fun i => γ (Z (Fin.castLE hk i))) ∂P| ≤
      max C (L : ℝ) * (k * risk s γ P) := by
  let X := fun Z : Config d N => fun i => pathOf (odeField s 1) T Z (Fin.castLE hk i)
  let Y := fun Z : Config d N => fun i => γ (Z (Fin.castLE hk i))
  let B := max C (L : ℝ)
  have hb : 0 ≤ B := le_max_of_le_right L.coe_nonneg
  have ig (f : Config d N → Fin k → Trace d T) (hf : Measurable f) :
      Integrable (fun Z => g (f Z)) P :=
    (integrable_const (C + ‖g 0‖)).mono' (hL.continuous.measurable.comp hf).aestronglyMeasurable
      (Eventually.of_forall fun Z =>
        (norm_le_norm_sub_add _ (g 0)).trans
          (add_le_add_left (by rw [← dist_eq_norm]; exact hC _ _) _))
  have iX := ig X (Measurable.of_eval fun i => trace_meas hs T _)
  have iY := ig Y (Measurable.of_eval fun i => hγ.comp (measurable_pi_apply _))
  have hsum : Integrable (fun Z => ∑ i, loss s γ Z (Fin.castLE hk i)) P :=
    integrable_finsetSum _ fun i _ => loss_int hs hγ _
  rw [← integral_sub iX iY, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ Z, ‖g (X Z) - g (Y Z)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ Z, B * ∑ i, loss s γ Z (Fin.castLE hk i) ∂P := by
      refine integral_mono (iX.sub iY).norm (hsum.const_mul _) fun Z => ?_
      change ‖g (X Z) - g (Y Z)‖ ≤ B * _
      rw [← dist_eq_norm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (min_dist_pi (X Z) (Y Z)) hb)
      rw [mul_min_of_nonneg _ _ hb, mul_one]
      exact le_min ((hC _ _).trans (le_max_left _ _))
        ((hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => loss_int hs hγ _)]
      simp [loss_expect hs hγ hsym, B]


theorem labels (hs : 0 ≤ s) (hγ : Measurable γ)
    (Q : (n : ℕ) → Measure (Config d n)) [∀ n, IsProbabilityMeasure (Q n)]
    (hsym : ∀ n, IsSymmetric (Q n))
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hi : InitCond f Q)
    (h : Tendsto (fun n => risk s γ (Q n)) atTop (𝓝 0)) :
    FixedLabelsLaw (fun N => N) (fun _ => odeField s 1) T Q (densMeas f) γ := by
  intro k hk
  let X := fun n (Z : Config d (k+n)) => fun i : Fin k =>
    pathOf (odeField s 1) T Z (Fin.castAdd n i)
  let Y := fun z : Config d k => fun i => γ (z i)
  have hm (n) : Measurable (X n) := Measurable.of_eval fun i => trace_meas hs T _
  have hym : Measurable Y := Measurable.of_eval fun i => hγ.comp (measurable_pi_apply _)
  have := Impl.LaneF.restore_densMeas_isProb hf
  have : IsProbabilityMeasure (prodLaw f k) := by unfold prodLaw; infer_instance
  have hmarg (n) : IsProbabilityMeasure (marg k n (Q (k+n))) := by
    unfold marg; exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval (fun _ => measurable_pi_apply _)).aemeasurable).2 inferInstance
  let μ : ProbabilityMeasure (Fin k → Trace d T) :=
    ⟨(prodLaw f k).map Y, (Measure.isProbabilityMeasure_map_iff hym.aemeasurable).2 inferInstance⟩
  let μs : ℕ → ProbabilityMeasure (Fin k → Trace d T) := fun n =>
    ⟨(Q (k+n)).map (X n), (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).2 inferInstance⟩
  have hμ : Tendsto μs atTop (𝓝 μ) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.2
    rintro g ⟨C,hC⟩ ⟨L,hL⟩
    have htest := kl_test (fun n => marg k n (Q (k+n))) (prodLaw f k) (hi.2 k hk)
      (hL.continuous.measurable.comp hym) (C + ‖g 0‖) (fun z => by
        rw [← Real.norm_eq_abs]
        refine (norm_le_norm_sub_add _ (g 0)).trans (add_le_add_left ?_ _)
        rw [← dist_eq_norm]
        exact hC _ _)
    have hs' : Tendsto (fun n => risk s γ (Q (k+n))) atTop (𝓝 0) :=
      h.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id)


    have hdiff : Tendsto (fun n => (∫ x, g x ∂(μs n))
        - ∫ z, (g ∘ Y) z ∂marg k n (Q (k+n))) atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) ?_
        (show Tendsto (fun n => max C (L:ℝ) * (k * risk s γ (Q (k+n)))) atTop (𝓝 0) by
          simpa using (hs'.const_mul (k : ℝ)).const_mul (max C (L:ℝ)))
      intro n
      change dist ((∫ x, g x ∂(Q (k+n)).map (X n)) - _) 0 ≤ _
      rw [Real.dist_eq, sub_zero, integral_map (hm n).aemeasurable
        hL.continuous.measurable.aestronglyMeasurable, marg, integral_map (show Measurable (fun Z : Config d (k+n) => fun i : Fin k => Z (Fin.castAdd n i)) from Measurable.of_eval fun i => measurable_pi_apply _).aemeasurable
        (hL.continuous.measurable.comp hym).aestronglyMeasurable]
      exact label_err hs hγ (hsym _) (Nat.le_add_right k n) g C hC hL
    change Tendsto _ _ (𝓝 (∫ x, g x ∂(prodLaw f k).map Y))
    rw [integral_map hym.aemeasurable hL.continuous.measurable.aestronglyMeasurable]
    simpa only [sub_add_cancel, zero_add, Function.comp_apply] using hdiff.add htest
  intro g ε hε
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ g
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 htest) ε hε)
  filter_upwards [eventually_ge_atTop (k+M)] with n hn hk'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk'
  have hbound := hM m (by omega)
  change dist (∫ x, g x ∂(Q (k+m)).map (X m)) (∫ x, g x ∂(prodLaw f k).map Y) < ε at hbound
  rw [Real.dist_eq, integral_map (hm m).aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_map hym.aemeasurable g.continuous.measurable.aestronglyMeasurable] at hbound
  exact hbound.le

