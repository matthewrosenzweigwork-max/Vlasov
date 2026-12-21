module

public import Mathlib
public import KineticRiesz.Impl.Holtsmark.Volterra
public import KineticRiesz.Impl.Holtsmark.ReferencePathGeneric

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/VolterraCar.lean, source sha256 fef1a131c633c1e38168e3f885d7a887a1a27d9b7d96c5e1f2fd25ccd03ed232.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: Caratheodory version of the Volterra existence/uniqueness theorems

Same statements as `Volterra.lean`, but `G` is not assumed jointly continuous: it only has to be
Lipschitz in the state (uniformly in time) and *integrable along continuous paths* (`PathInt`),
which holds e.g. for fields measurable in time.  All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral

set_option linter.unusedSectionVars false

namespace KineticRiesz.Impl.Holtsmark

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- `s ↦ G s (y s)` is locally integrable along every continuous path `y`. -/
@[expose] def PathInt (G : ℝ → B → B) : Prop :=
  ∀ y : ℝ → B, Continuous y → ∀ a b : ℝ, IntervalIntegrable (fun s => G s (y s)) volume a b

lemma PathInt.cOn {G : ℝ → B → B} (hG : PathInt G) {T : ℝ} (hT : 0 ≤ T) {y : ℝ → B}
    (hy : ContinuousOn y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => G s (y s)) volume 0 t := by
  have := hG (fun s => y (max 0 (min s T))) (hy.comp_continuous (by fun_prop) (clamp_mem hT)) 0 t
  refine this.congr fun s hs => ?_
  rw [uIoc_of_le ht.1] at hs
  simp only [clamp_eq (⟨hs.1.le, hs.2.trans ht.2⟩ : s ∈ Icc (0 : ℝ) T)]

lemma continuousOn_picardIter_car {G : ℝ → B → B} {a : ℝ → B} {T : ℝ} (hT : 0 ≤ T)
    (ha : ContinuousOn a (Icc 0 T)) (hG : PathInt G) (n : ℕ) :
    ContinuousOn (picardIter G a n) (Icc 0 T) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    have hint := hG.cOn hT ih ⟨hT, le_rfl⟩
    have := intervalIntegral.continuousOn_primitive_interval' hint
      (left_mem_uIcc (a := (0 : ℝ)) (b := T))
    rw [uIcc_of_le hT] at this
    exact ha.add this

lemma picardIter_succ_sub_le_car {G : ℝ → B → B} {a : ℝ → B} {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (ha : ContinuousOn a (Icc 0 T)) (hG : PathInt G)
    (hlip : ∀ s y y', ‖G s y - G s y'‖ ≤ L * ‖y - y'‖) :
    ∃ K : ℝ, ∀ (n : ℕ), ∀ t ∈ Icc (0 : ℝ) T,
      ‖picardIter G a (n + 1) t - picardIter G a n t‖ ≤ K * (L * t) ^ n / (n.factorial : ℝ) := by
  have hc1 : ContinuousOn (fun t => picardIter G a 1 t - picardIter G a 0 t) (Icc 0 T) :=
    (continuousOn_picardIter_car hT ha hG 1).sub (continuousOn_picardIter_car hT ha hG 0)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hc1
  refine ⟨K, fun n => ?_⟩
  induction n with
  | zero => intro t ht; simpa using hK t ht
  | succ n ih =>
    intro t ht
    have hy1 := hG.cOn hT (continuousOn_picardIter_car hT ha hG (n + 1)) ht
    have hy0 := hG.cOn hT (continuousOn_picardIter_car hT ha hG n) ht
    have hdiff : picardIter G a (n + 2) t - picardIter G a (n + 1) t =
        ∫ s in (0 : ℝ)..t, (G s (picardIter G a (n + 1) s) - G s (picardIter G a n s)) := by
      rw [picardIter_succ G a (n + 1) t, picardIter_succ G a n t,
        intervalIntegral.integral_sub hy1 hy0]
      abel
    rw [hdiff]
    exact norm_integral_sub_le hL hlip ht.1 (fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩)

/-- Uniqueness (Caratheodory version). -/
theorem volterra_unique_car {G : ℝ → B → B} {a : ℝ → B} {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hG : PathInt G) (hlip : ∀ s y y', ‖G s y - G s y'‖ ≤ L * ‖y - y'‖) {y y' : ℝ → B}
    (hy : ContinuousOn y (Icc 0 T)) (hy' : ContinuousOn y' (Icc 0 T))
    (he : ∀ t ∈ Icc (0 : ℝ) T, y t = a t + ∫ s in (0 : ℝ)..t, G s (y s))
    (he' : ∀ t ∈ Icc (0 : ℝ) T, y' t = a t + ∫ s in (0 : ℝ)..t, G s (y' s)) :
    ∀ t ∈ Icc (0 : ℝ) T, y t = y' t := by
  have hc : ContinuousOn (fun t => y t - y' t) (Icc 0 T) := hy.sub hy'
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hc
  have key : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      ‖y t - y' t‖ ≤ K * (L * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero => intro t ht; simpa using hK t ht
    | succ n ih =>
      intro t ht
      have h1 := hG.cOn hT hy ht
      have h2 := hG.cOn hT hy' ht
      have hdiff : y t - y' t = ∫ s in (0 : ℝ)..t, (G s (y s) - G s (y' s)) := by
        rw [he t ht, he' t ht, intervalIntegral.integral_sub h1 h2]; abel
      rw [hdiff]
      exact norm_integral_sub_le hL hlip ht.1 (fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩)
  intro t ht
  have hlim : Tendsto (fun n : ℕ => K * ((L * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 (K * 0)) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (L * t)).const_mul K
  rw [mul_zero] at hlim
  have : ‖y t - y' t‖ ≤ 0 := by
    refine ge_of_tendsto' hlim (fun n => ?_)
    simpa [mul_div_assoc] using key n t ht
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- Existence (Caratheodory version). -/
theorem exists_volterra_solution_car [CompleteSpace B] {G : ℝ → B → B} {a : ℝ → B} {L T : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (ha : ContinuousOn a (Icc 0 T)) (hG : PathInt G)
    (hlip : ∀ s y y', ‖G s y - G s y'‖ ≤ L * ‖y - y'‖) :
    ∃ y : ℝ → B,
      (∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun n => picardIter G a n t) atTop (𝓝 (y t))) ∧
      ContinuousOn y (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, y t = a t + ∫ s in (0 : ℝ)..t, G s (y s) := by
  obtain ⟨K, hK⟩ := picardIter_succ_sub_le_car (T := T) hL hT ha hG hlip
  have hK0 : 0 ≤ K := by
    have := hK 0 0 ⟨le_rfl, hT⟩
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at this
    exact (norm_nonneg _).trans this
  set d : ℕ → ℝ := fun n => K * (L * T) ^ n / (n.factorial : ℝ) with hd
  have hdsum : Summable d := by
    have := (Real.summable_pow_div_factorial (L * T)).mul_left K
    simpa [hd, mul_div_assoc] using this
  have hdist : ∀ t ∈ Icc (0 : ℝ) T, ∀ n : ℕ,
      dist (picardIter G a n t) (picardIter G a n.succ t) ≤ d n := by
    intro t ht n
    rw [dist_comm, dist_eq_norm]
    refine (hK n t ht).trans ?_
    have h1 : (L * t) ^ n ≤ (L * T) ^ n :=
      pow_le_pow_left₀ (mul_nonneg hL ht.1) (mul_le_mul_of_nonneg_left ht.2 hL) n
    simp only [hd]
    gcongr
  have hcauchy : ∀ t ∈ Icc (0 : ℝ) T, CauchySeq (fun n => picardIter G a n t) := by
    intro t ht
    exact cauchySeq_of_summable_dist (hdsum.of_nonneg_of_le (fun n => dist_nonneg) (hdist t ht))
  set y : ℝ → B := fun t => limUnder atTop (fun n => picardIter G a n t) with hy
  have hlim : ∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun n => picardIter G a n t) atTop (𝓝 (y t)) :=
    fun t ht => (hcauchy t ht).tendsto_limUnder
  set r : ℕ → ℝ := fun n => ∑' m, d (m + n) with hr
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_sum_nat_add d
  have htail : ∀ t ∈ Icc (0 : ℝ) T, ∀ n : ℕ, ‖picardIter G a n t - y t‖ ≤ r n := by
    intro t ht n
    have := dist_le_tsum_of_dist_le_of_tendsto d (hdist t ht) hdsum (hlim t ht) n
    rw [dist_eq_norm] at this
    simpa [hr, add_comm] using this
  have hunif : TendstoUniformlyOn (fun n => picardIter G a n) y atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(hr0.eventually (gt_mem_nhds hε))] with n hn x hx
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (htail x hx n) hn
  have hycont : ContinuousOn y (Icc 0 T) :=
    hunif.continuousOn (Frequently.of_forall fun n => continuousOn_picardIter_car hT ha hG n)
  refine ⟨y, hlim, hycont, ?_⟩
  intro t ht
  have hyint := hG.cOn hT hycont ht
  have hI : Tendsto (fun n => ∫ s in (0 : ℝ)..t, G s (picardIter G a n s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, G s (y s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hb : ∀ n, ‖(∫ s in (0 : ℝ)..t, G s (picardIter G a n s)) - ∫ s in (0 : ℝ)..t, G s (y s)‖
        ≤ t * (L * r n) := by
      intro n
      have hn := hG.cOn hT (continuousOn_picardIter_car hT ha hG n) ht
      rw [← intervalIntegral.integral_sub hn hyint]
      have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun s => G s (picardIter G a n s) - G s (y s)) (g := fun _ => L * r n) ht.1
        (Eventually.of_forall fun s hs => by
          have hs' : s ∈ Icc (0 : ℝ) T := hsub ⟨hs.1.le, hs.2⟩
          exact (hlip _ _ _).trans (mul_le_mul_of_nonneg_left (htail s hs' n) hL))
        intervalIntegrable_const
      refine this.trans (le_of_eq ?_)
      simp [mul_left_comm]
    refine squeeze_zero (fun n => norm_nonneg _) hb ?_
    simpa using (hr0.const_mul L).const_mul t
  have hlim2 : Tendsto (fun n => picardIter G a (n + 1) t) atTop (𝓝 (y t)) :=
    (hlim t ht).comp (tendsto_add_atTop_nat 1)
  have hlim3 : Tendsto (fun n => picardIter G a (n + 1) t) atTop
      (𝓝 (a t + ∫ s in (0 : ℝ)..t, G s (y s))) := by
    simp only [picardIter_succ]
    exact hI.const_add (a t)
  exact tendsto_nhds_unique hlim2 hlim3

end KineticRiesz.Impl.Holtsmark
