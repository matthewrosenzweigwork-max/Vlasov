module

public import Mathlib

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/Volterra.lean, source sha256 44be2613c1c9625ddaf50c06a1931279c9ecca08f5cff8e86d2d631ba5900aa3.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: deterministic Volterra (Picard) lemma

Pathwise core of the reference system (TeX eq:reference, lines 105-113).  For a continuous forcing
`a : ℝ → B` and a field `G : ℝ → B → B` that is jointly continuous and globally Lipschitz in the
space variable, the integral equation
`y t = a t + ∫ s in 0..t, G s (y s)` has a unique continuous solution on `[0,T]`, obtained as the
limit of the explicit Picard iterates `picardIter G a n`.

All declarations here are unconditional (no undischarged premises).
-/

open MeasureTheory Set Filter Topology intervalIntegral

namespace KineticRiesz.Impl.Holtsmark

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Picard iterates for `y t = a t + ∫ s in 0..t, G s (y s)`, started at the forcing `a`. -/
@[expose] noncomputable def picardIter (G : ℝ → B → B) (a : ℝ → B) : ℕ → ℝ → B
  | 0 => a
  | n + 1 => fun t => a t + ∫ s in (0 : ℝ)..t, G s (picardIter G a n s)

@[simp] lemma picardIter_zero (G : ℝ → B → B) (a : ℝ → B) : picardIter G a 0 = a := rfl

lemma picardIter_succ (G : ℝ → B → B) (a : ℝ → B) (n : ℕ) (t : ℝ) :
    picardIter G a (n + 1) t = a t + ∫ s in (0 : ℝ)..t, G s (picardIter G a n s) := rfl

omit [NormedSpace ℝ B] in
/-- Continuity of `s ↦ G s (y s)` from joint continuity of `G` and continuity of `y`. -/
lemma continuous_comp_of_continuous {G : ℝ → B → B}
    (hG : Continuous (fun p : ℝ × B => G p.1 p.2)) {y : ℝ → B} (hy : Continuous y) :
    Continuous (fun s => G s (y s)) :=
  hG.comp (continuous_id.prodMk hy)

lemma continuous_picardIter {G : ℝ → B → B} {a : ℝ → B} (ha : Continuous a)
    (hG : Continuous (fun p : ℝ × B => G p.1 p.2)) (n : ℕ) :
    Continuous (picardIter G a n) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    have hc := continuous_comp_of_continuous hG ih
    have : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, G s (picardIter G a n s)) :=
      intervalIntegral.continuous_primitive (fun u v => hc.intervalIntegrable u v) 0
    exact ha.add this

/-- Basic estimate: the oriented integral of a Lipschitz difference, on `[0,t]`, `t ≥ 0`,
when `‖u s - v s‖ ≤ K (L s)^n / n!`. -/
lemma norm_integral_sub_le {G : ℝ → B → B} {L K : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s y y', ‖G s y - G s y'‖ ≤ L * ‖y - y'‖) {u v : ℝ → B} {t : ℝ} (ht : 0 ≤ t)
    {n : ℕ}
    (huv : ∀ s ∈ Icc (0 : ℝ) t, ‖u s - v s‖ ≤ K * (L * s) ^ n / (n.factorial : ℝ)) :
    ‖∫ s in (0 : ℝ)..t, (G s (u s) - G s (v s))‖ ≤
      K * (L * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hg : IntervalIntegrable (fun s : ℝ => (K * L ^ (n + 1) / (n.factorial : ℝ)) * s ^ n)
      volume 0 t := by
    apply Continuous.intervalIntegrable
    fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_ hg).trans ?_
  · refine Filter.Eventually.of_forall (fun s hs => ?_)
    have hs' : s ∈ Icc (0 : ℝ) t := ⟨hs.1.le, hs.2⟩
    calc ‖G s (u s) - G s (v s)‖ ≤ L * ‖u s - v s‖ := hlip _ _ _
      _ ≤ L * (K * (L * s) ^ n / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (huv s hs') hL
      _ = (K * L ^ (n + 1) / (n.factorial : ℝ)) * s ^ n := by
          rw [mul_pow]; ring
  · rw [intervalIntegral.integral_const_mul, integral_pow]
    have hf : ((n + 1).factorial : ℝ) = (n + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [hf, mul_pow]
    field_simp
    simp

/-- Uniform factorial bound for successive Picard iterates on `[0,T]`. -/
lemma picardIter_succ_sub_le {G : ℝ → B → B} {a : ℝ → B} {L T : ℝ} (hL : 0 ≤ L)
    (ha : Continuous a) (hG : Continuous (fun p : ℝ × B => G p.1 p.2))
    (hlip : ∀ s y y', ‖G s y - G s y'‖ ≤ L * ‖y - y'‖) :
    ∃ K : ℝ, ∀ (n : ℕ), ∀ t ∈ Icc (0 : ℝ) T,
      ‖picardIter G a (n + 1) t - picardIter G a n t‖ ≤ K * (L * t) ^ n / (n.factorial : ℝ) := by
  have hc1 : Continuous (fun t => picardIter G a 1 t - picardIter G a 0 t) :=
    (continuous_picardIter ha hG 1).sub (continuous_picardIter ha hG 0)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hc1.continuousOn
  refine ⟨K, fun n => ?_⟩
  induction n with
  | zero => intro t ht; simpa using hK t ht
  | succ n ih =>
    intro t ht
    have hy1 := continuous_comp_of_continuous hG (continuous_picardIter ha hG (n + 1))
    have hy0 := continuous_comp_of_continuous hG (continuous_picardIter ha hG n)
    have hdiff : picardIter G a (n + 2) t - picardIter G a (n + 1) t =
        ∫ s in (0 : ℝ)..t, (G s (picardIter G a (n + 1) s) - G s (picardIter G a n s)) := by
      rw [picardIter_succ G a (n + 1) t, picardIter_succ G a n t,
        intervalIntegral.integral_sub (hy1.intervalIntegrable 0 t) (hy0.intervalIntegrable 0 t)]
      abel
    rw [hdiff]
    exact norm_integral_sub_le hL hlip ht.1 (fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩)


/-- Uniqueness of continuous solutions of the Volterra equation on `[0,T]`. -/
theorem volterra_unique {G : ℝ → B → B} {a : ℝ → B} {L T : ℝ} (hL : 0 ≤ L)
    (hG : Continuous (fun p : ℝ × B => G p.1 p.2))
    (hlip : ∀ s y y', ‖G s y - G s y'‖ ≤ L * ‖y - y'‖) {y y' : ℝ → B}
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
      have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      have h1 : IntervalIntegrable (fun s => G s (y s)) volume 0 t :=
        ContinuousOn.intervalIntegrable_of_Icc ht.1
          ((hG.comp_continuousOn (continuousOn_id.prodMk (hy.mono hsub))))
      have h2 : IntervalIntegrable (fun s => G s (y' s)) volume 0 t :=
        ContinuousOn.intervalIntegrable_of_Icc ht.1
          ((hG.comp_continuousOn (continuousOn_id.prodMk (hy'.mono hsub))))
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


/-- Existence for the Volterra equation on `[0,T]`: the Picard iterates converge (pointwise, and
uniformly) on `[0,T]` to a continuous solution. -/
theorem exists_volterra_solution [CompleteSpace B] {G : ℝ → B → B} {a : ℝ → B} {L T : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (ha : Continuous a)
    (hG : Continuous (fun p : ℝ × B => G p.1 p.2))
    (hlip : ∀ s y y', ‖G s y - G s y'‖ ≤ L * ‖y - y'‖) :
    ∃ y : ℝ → B,
      (∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun n => picardIter G a n t) atTop (𝓝 (y t))) ∧
      ContinuousOn y (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, y t = a t + ∫ s in (0 : ℝ)..t, G s (y s) := by
  obtain ⟨K, hK⟩ := picardIter_succ_sub_le (T := T) hL ha hG hlip
  have hK0 : 0 ≤ K := by
    have := hK 0 0 ⟨le_rfl, hT⟩
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at this
    exact (norm_nonneg _).trans this
  -- summable dominating series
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
    refine cauchySeq_of_summable_dist (hdsum.of_nonneg_of_le (fun n => dist_nonneg) (hdist t ht))
  set y : ℝ → B := fun t => limUnder atTop (fun n => picardIter G a n t) with hy
  have hlim : ∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun n => picardIter G a n t) atTop (𝓝 (y t)) :=
    fun t ht => (hcauchy t ht).tendsto_limUnder
  -- uniform tail bound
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
    hunif.continuousOn (Frequently.of_forall fun n => (continuous_picardIter ha hG n).continuousOn)
  refine ⟨y, hlim, hycont, ?_⟩
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hyint : IntervalIntegrable (fun s => G s (y s)) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1
      (hG.comp_continuousOn (continuousOn_id.prodMk (hycont.mono hsub)))
  have hI : Tendsto (fun n => ∫ s in (0 : ℝ)..t, G s (picardIter G a n s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, G s (y s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ n, ‖(∫ s in (0 : ℝ)..t, G s (picardIter G a n s)) - ∫ s in (0 : ℝ)..t, G s (y s)‖
        ≤ t * (L * r n) := by
      intro n
      have hn := continuous_comp_of_continuous hG (continuous_picardIter ha hG n)
      rw [← intervalIntegral.integral_sub (hn.intervalIntegrable 0 t) hyint]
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
