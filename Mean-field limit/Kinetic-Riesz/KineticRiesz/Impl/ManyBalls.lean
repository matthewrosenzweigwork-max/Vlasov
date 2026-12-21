module

public import KineticRiesz.Impl.Deletion
public import Mathlib.Probability.Moments.Variance
import all KineticRiesz.Impl.Deletion

/-!
# sec:many, the `s = 0` choice of centers (l.6176-6180) — LANE B

"For `s = 0` require in addition that each of two fixed small balls about `±r e₁` and of two about
`±r e_d`, strictly inside the center ball, contain at least `c n` centers. Choose `r > 0` fixed and
`c > 0` smaller than half the least of the four probabilities. This costs a factor `1 + o(1)` by the
law of large numbers and `N² B^d = o(1)`."

Internal helpers: a weak law of large numbers for counts (Chebyshev), the separation bound
`P(Sep_n^c) ≤ n² q`, and the resulting `P(four-ball event) → 1` and `1 + o(1)` deletion bound.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.ManyBalls

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- Weak law of large numbers, lower tail for counts: if `c < μ(S)`, the probability that fewer
than `c n` of `n` i.i.d. points lie in `S` tends to zero. -/
theorem count_lt_tendsto_zero (μ : Measure α) [IsProbabilityMeasure μ] {S : Set α}
    (hS : MeasurableSet S) [DecidablePred (· ∈ S)] {c : ℝ} (hc : c < μ.real S) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => μ)
      {ϖ | ((Finset.univ.filter fun i => ϖ i ∈ S).card : ℝ) < c * n}) atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ : ∃ p, p = μ.real S := ⟨_, rfl⟩
  rw [← hp] at hc
  have hδ : 0 < p - c := by linarith
  obtain ⟨X, hX⟩ : ∃ X : α → ℝ, X = S.indicator 1 := ⟨_, rfl⟩
  have hXm : Measurable X := by rw [hX]; exact measurable_one.indicator hS
  have hX01 : ∀ y, X y ∈ Set.Icc (0 : ℝ) 1 := fun y => by
    rw [hX]; by_cases h : y ∈ S <;> simp [h]
  have hXL : MemLp X 2 μ := MemLp.of_bound hXm.aestronglyMeasurable 1
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX01 y).1]; exact (hX01 y).2)
  have hXint : ∫ y, X y ∂μ = p := by rw [hX, integral_indicator_one hS, hp]
  have hVX : variance X μ ≤ 1 / 4 := by
    have := variance_le_sq_of_bounded (μ := μ) (ae_of_all _ hX01) hXm.aemeasurable
    norm_num at this ⊢; linarith
  -- bound for each `n ≥ 1`
  have key : ∀ n : ℕ, 1 ≤ n → Measure.pi (fun _ : Fin n => μ)
      {ϖ | ((Finset.univ.filter fun i => ϖ i ∈ S).card : ℝ) < c * n} ≤
        ENNReal.ofReal (1 / (4 * (p - c) ^ 2) / n) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    let π := Measure.pi (fun _ : Fin n => μ)
    let Y : (Fin n → α) → ℝ := ∑ i, fun ω => X (ω i)
    have hYapp : ∀ ω, Y ω = ∑ i, X (ω i) := fun ω => by simp [Y, Finset.sum_apply]
    have hYcount : ∀ ω : Fin n → α,
        ((Finset.univ.filter fun i => ω i ∈ S).card : ℝ) = Y ω := fun ω => by
      rw [hYapp, Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hX]; by_cases h : ω i ∈ S <;> simp [h]
    have hcomp : ∀ i : Fin n, ∫ ω, X (ω i) ∂π = p := fun i => by
      rw [← hXint, ← (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable
          (by rw [(measurePreserving_eval (fun _ : Fin n => μ) i).map_eq]
              exact hXm.aestronglyMeasurable)]
    have hint_i : ∀ i : Fin n, Integrable (fun ω : Fin n → α => X (ω i)) π := fun i =>
      Integrable.of_bound (hXm.comp (measurable_pi_apply i)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by
          show ‖X (ω i)‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (hX01 _).1]; exact (hX01 _).2)
    have hmean : π[Y] = n * p := by
      have : (fun ω => Y ω) = fun ω => ∑ i, X (ω i) := funext hYapp
      rw [show π[Y] = ∫ ω, ∑ i, X (ω i) ∂π from by rw [← this],
        integral_finsetSum _ fun i _ => hint_i i]
      simp only [hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hVY : variance Y π ≤ n / 4 := by
      have := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => X) (fun _ => hXL)
      rw [show Y = ∑ i, fun ω : Fin n → α => X (ω i) from rfl, this]
      calc ∑ _i : Fin n, variance X μ ≤ ∑ _i : Fin n, (1 / 4 : ℝ) :=
            Finset.sum_le_sum fun _ _ => hVX
        _ = n / 4 := by simp; ring
    have hYm : Measurable Y := by
      have : Y = fun ω => ∑ i, X (ω i) := funext hYapp
      rw [this]; exact Finset.measurable_sum _ fun i _ => hXm.comp (measurable_pi_apply i)
    have hYL : MemLp Y 2 π := MemLp.of_bound hYm.aestronglyMeasurable
      n (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, hYapp]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i, |X (ω i)| ≤ ∑ _i : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => by
                rw [abs_of_nonneg (hX01 _).1]; exact (hX01 _).2
          _ = n := by simp)
    have ht : 0 < (p - c) * n := mul_pos hδ hn'
    have hsub : {ϖ : Fin n → α | ((Finset.univ.filter fun i => ϖ i ∈ S).card : ℝ) < c * n} ⊆
        {ω | (p - c) * n ≤ |Y ω - π[Y]|} := fun ω hω => by
      simp only [Set.mem_ofPred_eq, hYcount] at hω ⊢
      rw [hmean, abs_sub_comm]
      exact (by nlinarith : (p - c) * n ≤ n * p - Y ω).trans (le_abs_self _)
    calc π {ϖ | ((Finset.univ.filter fun i => ϖ i ∈ S).card : ℝ) < c * n}
        ≤ π {ω | (p - c) * n ≤ |Y ω - π[Y]|} := measure_mono hsub
      _ ≤ ENNReal.ofReal (variance Y π / ((p - c) * n) ^ 2) := meas_ge_le_variance_div_sq hYL ht
      _ ≤ ENNReal.ofReal (1 / (4 * (p - c) ^ 2) / n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ (by positivity)]
          calc variance Y π ≤ n / 4 := hVY
            _ = 1 / (4 * (p - c) ^ 2) / n * ((p - c) * n) ^ 2 := by field_simp
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (4 * (p - c) ^ 2) / n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ((eventually_ge_atTop 1).mono key)

/-- Bernoulli in `ℝ≥0∞`: `1 - (1 - a)^n ≤ n a`. -/
theorem one_sub_pow_le (a : ℝ≥0∞) (n : ℕ) : 1 - (1 - a) ^ n ≤ n * a := by
  by_cases ha : 1 ≤ a
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact tsub_le_self.trans (ha.trans (le_mul_of_one_le_left zero_le
        (by exact_mod_cast hn)))
  rw [not_le] at ha
  have hat : a ≠ ⊤ := (ha.trans ENNReal.one_lt_top).ne
  obtain ⟨b, hb0, rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ a = ENNReal.ofReal b :=
    ⟨a.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hat).symm⟩
  have hb1 : b < 1 := by
    have := ha; rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at this
  have h1b : 0 ≤ 1 - b := by linarith
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hb0, ← ENNReal.ofReal_pow h1b,
    ← ENNReal.ofReal_sub _ (pow_nonneg h1b n), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := one_add_mul_le_pow (a := -b) (by linarith) n
  rw [← sub_eq_add_neg] at this
  linarith

open KineticRiesz KineticRiesz.Impl.Deletion

/-- The `s = 0` center event of sec:many: separation `8B` and the four-ball condition, copied
verbatim (with `(ϖ i).1` for `C i`) from the separation and `s = 0` clauses of G's
`IsAllowedCenters` (candidates_perturb_v1_1, l.6159-6181). -/
@[expose] def FourBallEvent {d n : ℕ} (B r ρ₄ c : ℝ) (ϖ : Fin n → Pos d × Pos d) : Prop :=
  (∀ i l, i ≠ l → 8 * B < ‖(ϖ i).1 - (ϖ l).1‖) ∧
    (∀ j : Fin d, (j.val = 0 ∨ j.val = d - 1) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      c * n ≤ ((Finset.univ.filter fun i =>
        ‖(ϖ i).1 - (σ * r) • EuclideanSpace.single j (1 : ℝ)‖ ≤ ρ₄).card : ℝ))

/-- Separation failure: `P(Sep_n^c) ≤ n² M (8B)^d |B_1|`. -/
theorem sep_compl_le {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ) (hc : LaneH.IsProbDens c)
    (hp : LaneH.IsProbDens p) {M : ℝ} (hM : ∀ x, c x ≤ M) {B : ℝ} (hB0 : 0 ≤ B) (n : ℕ) :
    Measure.pi (fun _ : Fin n => (LaneG.densLaw c).prod (LaneG.densLaw p))
        (sepSet Prod.fst (8 * B) (Fin n))ᶜ ≤
      ENNReal.ofReal (n * (n * (M * ((8 * B) ^ d * posBallVol d)))) := by
  have := isProbabilityMeasure_densLaw hc
  have := isProbabilityMeasure_densLaw hp
  have hM0 : 0 ≤ M := (hc.1 0).trans (hM 0)
  set μ := (LaneG.densLaw c).prod (LaneG.densLaw p)
  set q : ℝ≥0∞ := ENNReal.ofReal M * ENNReal.ofReal ((8 * B) ^ d * posBallVol d)
  have hq : ∀ x : Pos d × Pos d, μ {y | ‖y.1 - x.1‖ ≤ 8 * B} ≤ q := fun x =>
    (densLaw_prod_near_le c p hp hM (8 * B) x).trans
      (by rw [volume_closedBall_pos_eq hd x.1 (by linarith)])
  rw [measure_compl (measurableSet_sepSet measurable_fst _ _) (measure_ne_top _ _), measure_univ]
  calc 1 - Measure.pi (fun _ : Fin n => μ) (sepSet Prod.fst (8 * B) (Fin n))
      ≤ 1 - (1 - (n : ℝ≥0∞) * q) ^ n := tsub_le_tsub_left (pow_le_sep μ measurable_fst _ q hq n) 1
    _ ≤ n * (n * q) := one_sub_pow_le _ n
    _ = _ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ENNReal.ofReal_mul hM0, ENNReal.ofReal_natCast]

/-- `P(FourBallEvent) → 1` for i.i.d. `c ⊗ p` (bounded `c`), when `n² B_n^d → 0` and `c₄` is below
each of the four ball probabilities (l.6176-6180: law of large numbers and `N² B^d = o(1)`). -/
theorem fourBallEvent_tendsto_one {d : ℕ} (hd : 1 ≤ d) (c p : Pos d → ℝ) (hc : LaneH.IsProbDens c)
    (hp : LaneH.IsProbDens p) {M : ℝ} (hM : ∀ x, c x ≤ M) (B : ℕ → ℝ) (hB0 : ∀ n, 0 ≤ B n)
    (hB : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * B n ^ d) atTop (𝓝 0)) (r ρ₄ c₄ : ℝ)
    (h4 : ∀ j : Fin d, (j.val = 0 ∨ j.val = d - 1) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      c₄ < (LaneG.densLaw c
        (Metric.closedBall ((σ * r) • EuclideanSpace.single j (1 : ℝ)) ρ₄)).toReal) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => (LaneG.densLaw c).prod (LaneG.densLaw p))
      {ϖ | FourBallEvent (B n) r ρ₄ c₄ ϖ}) atTop (𝓝 1) := by
  have := isProbabilityMeasure_densLaw hc
  have := isProbabilityMeasure_densLaw hp
  have hM0 : 0 ≤ M := (hc.1 0).trans (hM 0)
  set μ := (LaneG.densLaw c).prod (LaneG.densLaw p) with hμ
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  have hsg : ∀ b, sg b = 1 ∨ sg b = -1 := fun b => by cases b <;> simp [sg]
  let ctr : Fin d → Bool → Pos d := fun j b => (sg b * r) • EuclideanSpace.single j (1 : ℝ)
  let J : Fin d → Prop := fun j => j.val = 0 ∨ j.val = d - 1
  let bad : (n : ℕ) → Fin d → Bool → Set (Fin n → Pos d × Pos d) := fun n j b =>
    if J j then {ϖ | ((Finset.univ.filter fun i => ‖(ϖ i).1 - ctr j b‖ ≤ ρ₄).card : ℝ) < c₄ * n}
    else ∅
  -- each bad event is asymptotically negligible (weak LLN)
  have hbad : ∀ j b, Tendsto (fun n => Measure.pi (fun _ : Fin n => μ) (bad n j b)) atTop (𝓝 0) := by
    intro j b
    by_cases hj : J j
    · simp only [bad]; split_ifs
      let S : Set (Pos d × Pos d) := {y | ‖y.1 - ctr j b‖ ≤ ρ₄}
      have hSm : MeasurableSet S :=
        measurableSet_le ((measurable_fst.sub_const _).norm) measurable_const
      have hSeq : S = Metric.closedBall (ctr j b) ρ₄ ×ˢ Set.univ := by
        ext y; simp [S, dist_eq_norm]
      have hμS : μ.real S = (LaneG.densLaw c (Metric.closedBall (ctr j b) ρ₄)).toReal := by
        rw [measureReal_def, hSeq, hμ, Measure.prod_prod, measure_univ, mul_one]
      have := count_lt_tendsto_zero μ hSm (c := c₄) (by rw [hμS]; exact h4 j hj (sg b) (hsg b))
      exact this
    · simp only [bad]; split_ifs
      simp only [measure_empty]; exact tendsto_const_nhds
  -- separation failure
  have hsepT : Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => μ)
      (sepSet Prod.fst (8 * B n) (Fin n))ᶜ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (n * (n * (M * ((8 * B n) ^ d *
        posBallVol d))))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have : (fun n : ℕ => (n : ℝ) * (n * (M * ((8 * B n) ^ d * posBallVol d)))) =
          fun n : ℕ => (M * 8 ^ d * posBallVol d) * ((n : ℝ) ^ 2 * B n ^ d) := by
        funext n; rw [mul_pow]; ring
      rw [this]
      simpa using hB.const_mul (M * 8 ^ d * posBallVol d)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => sep_compl_le hd c p hc hp hM (hB0 n) n
  -- total failure bound
  let u : ℕ → ℝ≥0∞ := fun n => Measure.pi (fun _ : Fin n => μ)
      (sepSet Prod.fst (8 * B n) (Fin n))ᶜ +
    ∑ j, ∑ b, Measure.pi (fun _ : Fin n => μ) (bad n j b)
  have hu : Tendsto u atTop (𝓝 0) := by
    have := hsepT.add (tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_finsetSum Finset.univ fun b _ => hbad j b)
    simpa only [Finset.sum_const_zero, add_zero] using this
  have hcompl : ∀ n, {ϖ : Fin n → Pos d × Pos d | FourBallEvent (B n) r ρ₄ c₄ ϖ}ᶜ ⊆
      (sepSet Prod.fst (8 * B n) (Fin n))ᶜ ∪ ⋃ j, ⋃ b, bad n j b := by
    intro n ϖ hϖ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, FourBallEvent, not_and_or] at hϖ
    rcases hϖ with h | h
    · exact Or.inl fun hs => h hs
    · right
      simp only [not_forall, not_le] at h
      obtain ⟨j, hj, σ, hσ, hlt⟩ := h
      simp only [Set.mem_iUnion]
      rcases hσ with rfl | rfl
      · refine ⟨j, true, ?_⟩
        have e : bad n j true = {ϖ : Fin n → Pos d × Pos d |
            ((Finset.univ.filter fun i => ‖(ϖ i).1 - ctr j true‖ ≤ ρ₄).card : ℝ) < c₄ * n} := by
          simp only [bad]; split_ifs with h'
          · rfl
          · exact absurd hj h'
        rw [e]; simpa [ctr, sg] using hlt
      · refine ⟨j, false, ?_⟩
        have e : bad n j false = {ϖ : Fin n → Pos d × Pos d |
            ((Finset.univ.filter fun i => ‖(ϖ i).1 - ctr j false‖ ≤ ρ₄).card : ℝ) < c₄ * n} := by
          simp only [bad]; split_ifs with h'
          · rfl
          · exact absurd hj h'
        rw [e]; simpa [ctr, sg] using hlt
  have hlow : ∀ n, 1 - u n ≤ Measure.pi (fun _ : Fin n => μ)
      {ϖ | FourBallEvent (B n) r ρ₄ c₄ ϖ} := by
    intro n
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = Measure.pi (fun _ : Fin n => μ) Set.univ := measure_univ.symm
      _ ≤ Measure.pi (fun _ : Fin n => μ) {ϖ | FourBallEvent (B n) r ρ₄ c₄ ϖ} +
          Measure.pi (fun _ : Fin n => μ) {ϖ | FourBallEvent (B n) r ρ₄ c₄ ϖ}ᶜ := by
        rw [← Set.union_compl_self {ϖ : Fin n → Pos d × Pos d | FourBallEvent (B n) r ρ₄ c₄ ϖ}]
        exact measure_union_le _ _
      _ ≤ _ := by
        gcongr
        refine (measure_mono (hcompl n)).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
        refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact measure_iUnion_fintype_le _ _
  have h1 : Tendsto (fun n => 1 - u n) atTop (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hu (Or.inl ENNReal.one_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hlow
    fun n => prob_le_one

/-- The four-ball event is measurable. -/
theorem measurableSet_fourBallEvent {d n : ℕ} (B r ρ₄ c₄ : ℝ) :
    MeasurableSet {ϖ : Fin n → Pos d × Pos d | FourBallEvent B r ρ₄ c₄ ϖ} := by
  have hcard : ∀ x : Pos d, Measurable fun ϖ : Fin n → Pos d × Pos d =>
      ((Finset.univ.filter fun i => ‖(ϖ i).1 - x‖ ≤ ρ₄).card : ℝ) := fun x => by
    simp only [Finset.natCast_card_filter]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurableSet_le (((measurable_pi_apply i).fst.sub_const x).norm) measurable_const)
      measurable_const measurable_const
  have hset : {ϖ : Fin n → Pos d × Pos d | FourBallEvent B r ρ₄ c₄ ϖ} =
      sepSet Prod.fst (8 * B) (Fin n) ∩ ⋂ j : Fin d, ⋂ b : Bool,
        {ϖ | (j.val = 0 ∨ j.val = d - 1) → c₄ * n ≤ ((Finset.univ.filter fun i =>
          ‖(ϖ i).1 - ((if b then (1 : ℝ) else -1) * r) • EuclideanSpace.single j (1 : ℝ)‖ ≤ ρ₄).card : ℝ)} := by
    ext ϖ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, FourBallEvent]
    refine and_congr Iff.rfl ⟨fun h j b hj => h j hj _ (by cases b <;> simp), fun h j hj σ hσ => ?_⟩
    rcases hσ with rfl | rfl
    · simpa using h j true hj
    · simpa using h j false hj
  rw [hset]
  refine (measurableSet_sepSet measurable_fst _ _).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun b => ?_)
  by_cases hj : j.val = 0 ∨ j.val = d - 1
  · simp only [hj, true_implies]
    exact measurableSet_le measurable_const (hcard _)
  · simp only [hj, false_implies, Set.ofPred_true]
    exact MeasurableSet.univ

/-- The `s = 0` parameter law of sec:many (l.6162-6180): `L` independent restricted (center, boost)
pairs conditioned on separation `8B` and the four-ball condition. The `s = 0` counterpart of
H's `paramLaw`; a single shared helper object for G's and H's consumers (not frozen). -/
@[expose] noncomputable def paramLaw0 {d : ℕ} (L : ℕ) (cη pη : Pos d → ℝ) (B r ρ₄ c : ℝ) :
    Measure (Fin L → Pos d × Pos d) :=
  ProbabilityTheory.cond (Measure.pi (fun _ : Fin L => (LaneG.densLaw cη).prod (LaneG.densLaw pη)))
    {ϖ | FourBallEvent B r ρ₄ c ϖ}

/-- (i) Every sample of `paramLaw0` satisfies the separation and four-ball conditions. -/
theorem paramLaw0_ae {d : ℕ} (L : ℕ) (cη pη : Pos d → ℝ) (B r ρ₄ c : ℝ) :
    ∀ᵐ ϖ ∂(paramLaw0 L cη pη B r ρ₄ c), FourBallEvent B r ρ₄ c ϖ := by
  rw [ae_iff, paramLaw0, ProbabilityTheory.cond_apply (measurableSet_fourBallEvent B r ρ₄ c)]
  have : {ϖ : Fin L → Pos d × Pos d | FourBallEvent B r ρ₄ c ϖ} ∩
      {ϖ | ¬FourBallEvent B r ρ₄ c ϖ} = ∅ := by
    ext ϖ; simp
  rw [this, measure_empty, mul_zero]

/-- `n² ((m n)^{-D})^d → 0` for `m ≥ 1` and `2/d < D` (with `B = N^{-D}`, `N = m n`; the source
takes `D = 3`). -/
theorem tendsto_sq_mul_sepB {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {D : ℝ} (hD : 2 / (d : ℝ) < D) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (((m * n : ℕ) : ℝ) ^ (-D)) ^ d) atTop (𝓝 0) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hy : 0 < D * d - 2 := by rw [div_lt_iff₀ hd0] at hD; linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(D * d - 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
    push_cast; nlinarith [(by exact_mod_cast hm : (1 : ℝ) ≤ m)]
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  calc (n : ℝ) ^ 2 * ((m * n : ℕ) : ℝ) ^ (-D * d)
      ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (-D * d) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn0 hmn
          (show -D * (d : ℝ) ≤ 0 by rw [neg_mul]; linarith)) (by positivity)
    _ = (n : ℝ) ^ (-(D * d - 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn0]; congr 1; push_cast; ring

/-- (ii), (iii) for `paramLaw0` with `B = N^{-D}`, `N = m n` (the source: `m = 2`, `D = 3`):
eventually `P(Sep ∩ Four) ≠ 0` and `paramLaw0` is a probability measure; and for fixed `k`, `ε > 0`,
eventually the law of the first `k` groups is at most `(1 + ε)` times the restricted product law. -/
theorem paramLaw0_eventually {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (c p : Pos d → ℝ)
    (hc : LaneH.IsProbDens c) (hp : LaneH.IsProbDens p) {M : ℝ} (hM : ∀ x, c x ≤ M) {D : ℝ}
    (hD : 2 / (d : ℝ) < D) (r ρ₄ c₄ : ℝ)
    (h4 : ∀ j : Fin d, (j.val = 0 ∨ j.val = d - 1) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      c₄ < (LaneG.densLaw c
        (Metric.closedBall ((σ * r) • EuclideanSpace.single j (1 : ℝ)) ρ₄)).toReal) :
    (∀ᶠ n : ℕ in atTop,
      Measure.pi (fun _ : Fin n => (LaneG.densLaw c).prod (LaneG.densLaw p))
          {ϖ | FourBallEvent (((m * n : ℕ) : ℝ) ^ (-D)) r ρ₄ c₄ ϖ} ≠ 0 ∧
        IsProbabilityMeasure (paramLaw0 n c p (((m * n : ℕ) : ℝ) ^ (-D)) r ρ₄ c₄)) ∧
    ∀ k : ℕ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ hk : k ≤ n,
      (paramLaw0 n c p (((m * n : ℕ) : ℝ) ^ (-D)) r ρ₄ c₄).map
          (fun ϖ (i : Fin k) => ϖ (Fin.castLE hk i)) ≤
        ENNReal.ofReal (1 + ε) • Measure.pi (fun _ : Fin k =>
          (LaneG.densLaw c).prod (LaneG.densLaw p)) := by
  have := isProbabilityMeasure_densLaw hc
  have := isProbabilityMeasure_densLaw hp
  have hT := fourBallEvent_tendsto_one hd c p hc hp hM (fun n => ((m * n : ℕ) : ℝ) ^ (-D))
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) (tendsto_sq_mul_sepB hd hm hD) r ρ₄ c₄ h4
  refine ⟨?_, fun k ε hε => ?_⟩
  · filter_upwards [hT.eventually (lt_mem_nhds zero_lt_one)] with n hn
    exact ⟨hn.ne', ProbabilityTheory.cond_isProbabilityMeasure hn.ne'⟩
  have hlt : (ENNReal.ofReal (1 + ε))⁻¹ < 1 :=
    ENNReal.inv_lt_one.2 (ENNReal.one_lt_ofReal.2 (by linarith))
  filter_upwards [hT.eventually (lt_mem_nhds hlt)] with n hn hk
  set μ := (LaneG.densLaw c).prod (LaneG.densLaw p)
  set E := {ϖ : Fin n → Pos d × Pos d | FourBallEvent (((m * n : ℕ) : ℝ) ^ (-D)) r ρ₄ c₄ ϖ}
  have hinv : (Measure.pi (fun _ : Fin n => μ) E)⁻¹ ≤ ENNReal.ofReal (1 + ε) :=
    ENNReal.inv_le_iff_inv_le.2 hn.le
  have hf : Measurable (fun (ϖ : Fin n → Pos d × Pos d) (i : Fin k) => ϖ (Fin.castLE hk i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castLE hk i)
  rw [Measure.le_iff]
  intro A hA
  rw [Measure.map_apply hf hA, paramLaw0, ProbabilityTheory.cond_apply' (hf hA),
    Measure.smul_apply, smul_eq_mul]
  have hsub : E ∩ (fun (ϖ : Fin n → Pos d × Pos d) (i : Fin k) => ϖ (Fin.castLE hk i)) ⁻¹' A ⊆
      sepSet Prod.fst (8 * ((m * n : ℕ) : ℝ) ^ (-D)) (Fin n) ∩
        {ϖ | (fun i : Fin k => ϖ (Fin.castLE hk i)) ∈ A} := fun ϖ h => ⟨h.1.1, h.2⟩
  calc (Measure.pi (fun _ : Fin n => μ) E)⁻¹ * Measure.pi (fun _ : Fin n => μ)
        (E ∩ (fun (ϖ : Fin n → Pos d × Pos d) (i : Fin k) => ϖ (Fin.castLE hk i)) ⁻¹' A)
      ≤ ENNReal.ofReal (1 + ε) * (Measure.pi (fun _ : Fin k => μ) A * 1) := by
        refine mul_le_mul' hinv ((measure_mono hsub).trans
          ((pi_sepSet_inter_firstK_le μ Prod.fst _ hk A).trans ?_))
        exact mul_le_mul_right prob_le_one _
    _ = _ := by rw [mul_one]

/-- A density vanishing outside the closed `ρ`-ball gives a law concentrated on that ball. -/
theorem densLaw_ae_norm_le {d : ℕ} {q : Pos d → ℝ} {ρ : ℝ} (hq : ∀ x, ρ < ‖x‖ → q x = 0) :
    ∀ᵐ x ∂(LaneG.densLaw q), ‖x‖ ≤ ρ := by
  rw [ae_iff]
  unfold LaneG.densLaw
  have hs : MeasurableSet {x : Pos d | ¬ ‖x‖ ≤ ρ} :=
    (isClosed_le continuous_norm continuous_const).isOpen_compl.measurableSet
  rw [withDensity_apply' _ {x : Pos d | ¬ ‖x‖ ≤ ρ}]
  rw [setLIntegral_congr_fun hs (g := fun _ => 0) (fun x hx => by
    simp only [Set.mem_ofPred_eq, not_le] at hx
    simp [hq x hx])]
  simp

/-- "hsupp": if `cη` vanishes outside the closed `ρC`-ball and `pη` outside the closed `ρP`-ball,
almost every sample of `paramLaw0` has all centers in the `ρC`-ball and all boosts in the
`ρP`-ball (the compact restrictions of l.6162-6166). -/
theorem paramLaw0_ae_supp {d : ℕ} (L : ℕ) {cη pη : Pos d → ℝ} {ρC ρP : ℝ}
    (hcη : ∀ x, ρC < ‖x‖ → cη x = 0) (hpη : ∀ x, ρP < ‖x‖ → pη x = 0) (B r ρ₄ c : ℝ) :
    ∀ᵐ ϖ ∂(paramLaw0 L cη pη B r ρ₄ c), ∀ i, ‖(ϖ i).1‖ ≤ ρC ∧ ‖(ϖ i).2‖ ≤ ρP := by
  have : SigmaFinite (LaneG.densLaw cη) := by unfold LaneG.densLaw; infer_instance
  have : SigmaFinite (LaneG.densLaw pη) := by unfold LaneG.densLaw; infer_instance
  have hcoord : ∀ i : Fin L, ∀ᵐ ϖ ∂(Measure.pi (fun _ : Fin L =>
      (LaneG.densLaw cη).prod (LaneG.densLaw pη))), ‖(ϖ i).1‖ ≤ ρC ∧ ‖(ϖ i).2‖ ≤ ρP := by
    intro i
    have h1 := densLaw_ae_norm_le hcη
    have h2 := densLaw_ae_norm_le hpη
    rw [ae_iff] at h1 h2 ⊢
    have hset : {ϖ : Fin L → Pos d × Pos d | ¬ (‖(ϖ i).1‖ ≤ ρC ∧ ‖(ϖ i).2‖ ≤ ρP)} ⊆
        Function.eval i ⁻¹' ({x : Pos d | ¬ ‖x‖ ≤ ρC} ×ˢ Set.univ) ∪
          Function.eval i ⁻¹' (Set.univ ×ˢ {x : Pos d | ¬ ‖x‖ ≤ ρP}) := by
      intro ϖ hϖ
      simp only [Set.mem_ofPred_eq, not_and_or] at hϖ
      rcases hϖ with h | h
      · exact Or.inl ⟨h, trivial⟩
      · exact Or.inr ⟨trivial, h⟩
    refine measure_mono_null hset (measure_union_null ?_ ?_)
    · refine Measure.pi_eval_preimage_null _ ?_
      rw [Measure.prod_prod, h1, zero_mul]
    · refine Measure.pi_eval_preimage_null _ ?_
      rw [Measure.prod_prod, h2, mul_zero]
  unfold paramLaw0
  exact ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_all_iff.2 hcoord)

end KineticRiesz.Impl.ManyBalls
