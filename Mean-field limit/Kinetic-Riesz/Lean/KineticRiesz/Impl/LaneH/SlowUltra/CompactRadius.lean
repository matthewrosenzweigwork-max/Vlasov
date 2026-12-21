module
public import KineticRiesz.Impl.LaneH.SlowUltra.ConditionedCentralLog

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz
open scoped ENNReal
variable {d N : ℕ}

def radiusEvent (d N n : ℕ) : Set (Config d N) :=
  everyLabel N (Metric.closedBall (0 : Phase d) (n : ℝ))

def radiusConditional (P : Measure (Config d N)) (n : ℕ) : Measure (Config d N) :=
  if P (radiusEvent d N n) = 0 then P else cond P (radiusEvent d N n)

theorem radiusEvent_measurable (n : ℕ) : MeasurableSet (radiusEvent d N n) :=
  measurable_everyLabel Metric.isClosed_closedBall.measurableSet N

theorem radiusEvent_tendsto (P : Measure (Config d N)) [IsProbabilityMeasure P] :
    Tendsto (fun n : ℕ => P (radiusEvent d N n)) atTop (𝓝 1) := by
  have hm : Monotone (radiusEvent d N) := by
    intro n m hnm Z hZ j
    exact Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hnm) (hZ j)
  have hU : (⋃ n, radiusEvent d N n) = univ := by
    apply eq_univ_of_forall
    intro Z
    obtain ⟨n,hn⟩ := exists_nat_ge ‖Z‖
    apply mem_iUnion.2
    refine ⟨n,fun j => Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    exact (norm_le_pi_norm Z j).trans hn
  change Tendsto (P ∘ radiusEvent d N) atTop (𝓝 1)
  simpa only [hU,measure_univ] using tendsto_measure_iUnion_atTop (μ := P) hm

instance radiusConditional_probability (P : Measure (Config d N)) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (radiusConditional P n) := by
  by_cases h : P (radiusEvent d N n) = 0
  · simpa only [radiusConditional,ite_eq_left h] using (inferInstance : IsProbabilityMeasure P)
  · simpa only [radiusConditional,ite_eq_right h] using (cond_isProbabilityMeasure h :
      IsProbabilityMeasure (cond P (radiusEvent d N n)))

theorem radiusConditional_good (P : Measure (Config d N)) [IsProbabilityMeasure P]
    (hP : IsSymmetric P) {n : ℕ} (hp : P (radiusEvent d N n) ≠ 0) :
    IsSymmetric (radiusConditional P n) ∧
    (∀ᵐ Z ∂radiusConditional P n, Z ∈ radiusEvent d N n) :=
  by
    rw [radiusConditional,ite_eq_right hp]
    refine ⟨symmetric_cond hP (radiusEvent_measurable n) ?_,?_⟩
    · intro Z σ
      constructor
      · intro h j
        simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (σ.symm j)
      · intro h j
        exact h (σ j)
    · unfold ProbabilityTheory.cond
      exact Measure.ae_smul_measure (ae_restrict_mem (radiusEvent_measurable n)) _

theorem radiusConditional_toReal_tendsto (P : Measure (Config d N)) [IsProbabilityMeasure P] :
    Tendsto (fun n : ℕ => (P (radiusEvent d N n)).toReal) atTop (𝓝 (1 : ℝ)) := by
  change Tendsto (ENNReal.toReal ∘ fun n => P (radiusEvent d N n)) atTop (𝓝 1)
  simpa only [ENNReal.toReal_one] using
    (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp (radiusEvent_tendsto P)

theorem radiusConditional_map_domination (P : Measure (Config d N)) [IsProbabilityMeasure P]
    {Y : Type*} [MeasurableSpace Y] {F : Config d N → Y} (hF : Measurable F) :
    ∀ᶠ n in atTop, let a := (P (radiusEvent d N n)).toReal
      0 < a ∧ a ≤ 1 ∧ ENNReal.ofReal a • (radiusConditional P n).map F ≤ P.map F := by
  filter_upwards [(radiusConditional_toReal_tendsto P).eventually (eventually_gt_nhds zero_lt_one)]
    with n hn
  refine ⟨hn,?_,?_⟩
  · simpa only [ENNReal.toReal_one] using (ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := P) (s := radiusEvent d N n)))
  · have h0 := (ENNReal.toReal_pos_iff.mp hn).1.ne'
    rw [ENNReal.ofReal_toReal (measure_ne_top P _),radiusConditional,ite_eq_right h0]
    exact projected_cond_domination h0 hF

theorem radiusConditional_integral_tendsto (P : Measure (Config d N)) [IsProbabilityMeasure P]
    {p : Config d N → ℝ} (hm : Measurable p) (hi : Integrable p P) :
    Tendsto (fun n => ∫ Z, p Z ∂radiusConditional P n) atTop (𝓝 (∫ Z, p Z ∂P)) := by
  exact integral_tendsto_of_domination hm hi (radiusConditional_toReal_tendsto P)
    (by simpa only [Measure.map_id] using radiusConditional_map_domination P measurable_id)

theorem radiusConditional_entropy_upper (P : Measure (Config d N)) [IsProbabilityMeasure P]
    {Y : Type*} [MeasurableSpace Y] {F : Config d N → Y} (hF : Measurable F)
    {Q : Measure Y} [IsProbabilityMeasure Q] (hKL : klDiv (P.map F) Q ≠ ∞) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, klDiv ((radiusConditional P n).map F) Q ≤ klDiv (P.map F) Q + ENNReal.ofReal δ := by
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have (n : ℕ) : IsProbabilityMeasure ((radiusConditional P n).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  exact klDiv_upper_of_domination_tendsto hKL (radiusConditional_toReal_tendsto P)
    (radiusConditional_map_domination P hF) δ hδ

end KineticRiesz.Impl.LaneH.SlowUltra
