module

public import KineticRiesz.Impl.LaneG.FailEntAllowed
public import KineticRiesz.Impl.LaneG.FailEntAllowedZero
public import KineticRiesz.LaneG.FailureE1
import all KineticRiesz.Impl.Deletion

/-!
# th:failure (iii), node Fiii1: conditioned centres and deletion ratios (k selected groups)

Source l.6164-6175 ("on deleting any fixed `j` groups, the ratio of the separation probabilities
for the reduced and full samples is at most `(1 - C N B^d)^{-j} = 1 + o(1)`") and l.6366-6367
("we retained separation only among the unselected centers").

Form (B's N2, k-general): for every predicate `sel` of selected indices with at most `k` members, and
every probability law `θ` of the internal parameters, eventually in `n`,
`(1-ε) · (cp ⊗ θ)^{⊗n}[| allowed] ≤ (cp ⊗ θ)^{⊗n}[| separation among the unselected centres]`.
The right side leaves the selected coordinates free (consumer: Fiii5 factorisation).

* `smul_cond_le_cond` (generic): `c μ(R) ≤ μ(A)`, `A ⊆ R` give `c • μ[|A] ≤ μ[|R]`;
* `sepOff`, `pi_sepOff` (separation off a predicate has the probability of `#unselected` points);
* `pow_mul_pi_sepOff_le` (deletion ratio, from B's `sep_add_ge`);
* `fiii1_cond_le` (the node, both `s > 0` and `s = 0`). Author C, reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Impl.Deletion
open scoped ENNReal

/-- Comparison of two conditionings. -/
theorem smul_cond_le_cond {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A R : Set Ω} (hA : MeasurableSet A) (hR : MeasurableSet R) (hAR : A ⊆ R) {c : ℝ≥0∞}
    (hc : c * μ R ≤ μ A) : c • μ[|A] ≤ μ[|R] := by
  refine Measure.le_iff.2 fun E hE => ?_
  rw [Measure.smul_apply, smul_eq_mul, cond_apply hA, cond_apply hR]
  rcases eq_or_ne (μ A) 0 with h0 | h0
  · rw [measure_mono_null inter_subset_left h0, mul_zero, mul_zero]
    exact bot_le
  have hR0 : μ R ≠ 0 := fun h => h0 (measure_mono_null hAR h)
  have hRt : μ R ≠ ∞ := measure_ne_top _ _
  have hAt : μ A ≠ ∞ := measure_ne_top _ _
  have hc' : c ≤ μ A / μ R := (ENNReal.le_div_iff_mul_le (Or.inl hR0) (Or.inl hRt)).2 hc
  calc c * ((μ A)⁻¹ * μ (A ∩ E)) ≤ μ A / μ R * ((μ A)⁻¹ * μ (A ∩ E)) := by gcongr
    _ = (μ R)⁻¹ * μ (A ∩ E) := by
        rw [div_eq_mul_inv, mul_comm (μ A), mul_assoc, ← mul_assoc (μ A), ENNReal.mul_inv_cancel h0 hAt,
          one_mul]
    _ ≤ (μ R)⁻¹ * μ (R ∩ E) := by gcongr

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- Separation among the indices outside `sel`. -/
def sepOff (g : α → E) (δ : ℝ) {n : ℕ} (sel : Fin n → Prop) : Set (Fin n → α) :=
  {ϖ | ∀ i l, ¬ sel i → ¬ sel l → i ≠ l → δ < ‖g (ϖ i) - g (ϖ l)‖}

omit [MeasurableSpace α] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem sepSet_subset_sepOff (g : α → E) (δ : ℝ) {n : ℕ} (sel : Fin n → Prop) :
    sepSet g δ (Fin n) ⊆ sepOff g δ sel :=
  fun _ h i l _ _ hil => h i l hil

theorem measurableSet_sepOff {g : α → E} (hg : Measurable g) (δ : ℝ) {n : ℕ} (sel : Fin n → Prop) :
    MeasurableSet (sepOff g δ sel) := by
  have : sepOff g δ sel = ⋂ i, ⋂ l, {ϖ : Fin n → α | ¬ sel i → ¬ sel l → i ≠ l →
      δ < ‖g (ϖ i) - g (ϖ l)‖} := by ext; simp [sepOff]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun l => ?_
  exact (MeasurableSet.const _).imp ((MeasurableSet.const _).imp ((MeasurableSet.const _).imp
    (measurableSet_lt measurable_const
      (((hg.comp (measurable_pi_apply i)).sub (hg.comp (measurable_pi_apply l))).norm))))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The separation probability off `sel` is that of the unselected points. -/
theorem pi_sepOff (μ : Measure α) [IsProbabilityMeasure μ] (g : α → E) (δ : ℝ) {n : ℕ}
    (sel : Fin n → Prop) [DecidablePred sel] :
    Measure.pi (fun _ : Fin n => μ) (sepOff g δ sel) =
      Measure.pi (fun _ : {i // ¬ sel i} => μ) (sepSet g δ {i // ¬ sel i}) := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) sel
  have hset : sepOff g δ sel = (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => α) sel) ⁻¹'
      (univ ×ˢ sepSet g δ {i // ¬ sel i}) := by
    ext ϖ
    simp only [sepOff, sepSet, mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, true_and,
      MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    constructor
    · intro h i l hil
      exact h i l i.2 l.2 (fun h' => hil (Subtype.ext h'))
    · intro h i l hi hl hil
      exact h ⟨i, hi⟩ ⟨l, hl⟩ (fun h' => hil (congrArg Subtype.val h'))
  rw [hset, hmp.measure_preimage_equiv, Measure.prod_prod, measure_univ, one_mul]

/-- Deletion ratio: `(1 - n q)^k P(Sep off sel) ≤ P(Sep_n)` when `sel` has at most `k` members. -/
theorem pow_mul_pi_sepOff_le (μ : Measure α) [IsProbabilityMeasure μ] {g : α → E} (hg : Measurable g)
    (δ : ℝ) (q : ℝ≥0∞) (hq : ∀ x, μ {y | ‖g y - g x‖ ≤ δ} ≤ q) {n k : ℕ}
    (sel : Fin n → Prop) [DecidablePred sel] (hk : Fintype.card {i // sel i} ≤ k) :
    (1 - (n : ℝ≥0∞) * q) ^ k * Measure.pi (fun _ : Fin n => μ) (sepOff g δ sel) ≤
      Measure.pi (fun _ : Fin n => μ) (sepSet g δ (Fin n)) := by
  set k' := Fintype.card {i // sel i} with hk'
  set n' := Fintype.card {i // ¬ sel i} with hn'
  have hsum : n' + k' = n := by
    rw [hn', hk', Fintype.card_subtype_compl, Fintype.card_fin]
    have : Fintype.card {i // sel i} ≤ n := by
      simpa using Fintype.card_subtype_le sel
    omega
  rw [pi_sepOff, pi_sepSet_eq_card]
  have h1 : (1 - (n : ℝ≥0∞) * q) ^ k ≤ (1 - (n : ℝ≥0∞) * q) ^ k' :=
    pow_le_pow_right_of_le_one' tsub_le_self hk
  have h2 := sep_add_ge μ hg δ q hq n' k'
  rw [hsum] at h2
  calc (1 - (n : ℝ≥0∞) * q) ^ k * Measure.pi (fun _ : Fin n' => μ) (sepSet g δ (Fin n'))
      ≤ (1 - (n : ℝ≥0∞) * q) ^ k' * Measure.pi (fun _ : Fin n' => μ) (sepSet g δ (Fin n')) := by
        gcongr
    _ ≤ _ := h2

/-- Variant of B's `eventually_sepQ_sepB_le` (ManyAllowedPos) with an arbitrary threshold `t > 0`
(proof pattern reused from B, provenance: Impl/ManyAllowedPos.lean). -/
theorem eventually_sepQ_sepB_le_t {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {M : ℝ} (hM0 : 0 ≤ M)
    {D : ℝ} (hD : 1 / (d : ℝ) < D) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * sepQ M d (sepB D (m * n)) ≤ t := by
  have hDpos : 0 < D := lt_trans (by positivity) hD
  refine eventually_of_succ ?_
  filter_upwards [eventually_sepQ_le hd M hD ht] with k hk
  refine le_trans ?_ hk
  have hL : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hB : sepB D (m * (k + 1)) ≤ ((k + 1 : ℕ) : ℝ) ^ (-D) := by
    unfold sepB
    refine Real.rpow_le_rpow_of_nonpos hL ?_ (by linarith)
    have : ((k + 1 : ℕ) : ℝ) ≤ ((m * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left (k + 1) hm
    exact this
  have hB0 : 0 ≤ sepB D (m * (k + 1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold sepQ
  have hV := posBallVol_nonneg d
  gcongr

/-- Bernoulli in the form used below. -/
theorem one_sub_le_pow_one_sub {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    1 - ε ≤ (1 - min ε 1 / ((k : ℝ) + 1)) ^ (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ht0 : 0 ≤ min ε 1 / ((k : ℝ) + 1) := div_nonneg (le_min hε.le zero_le_one) hk.le
  have ht1 : min ε 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hk]; linarith [min_le_right ε 1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hb := one_add_mul_le_pow (a := -(min ε 1 / ((k : ℝ) + 1))) (by linarith) (k + 1)
  have he : ((k + 1 : ℕ) : ℝ) * -(min ε 1 / ((k : ℝ) + 1)) = -min ε 1 := by
    push_cast; field_simp
  rw [he, ← sub_eq_add_neg, ← sub_eq_add_neg] at hb
  linarith [min_le_left ε 1]

/-- Fiii1: conditioning on the allowed event is dominated, up to `1 - ε`, by conditioning on the
separation of the unselected centres only (at most `k` selected), eventually in `n`. -/
theorem fiii1_cond_le {d : ℕ} {s : ℝ} (hsr : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) {δ : FailData d}
    (hδ : IsFailData d s δ) (j k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {Θ : Type} [MeasurableSpace Θ] (θ : Measure Θ) [IsProbabilityMeasure θ]
      (sel : Fin n → Prop) [DecidablePred sel], Fintype.card {i // sel i} ≤ k →
      ENNReal.ofReal (1 - ε) •
          (Measure.pi (fun _ : Fin n => (cpLaw δ j).prod θ))[|{ω | IsAllowedCenters d s δ.D δ.ρC δ.ρP
            δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n (fun i => (ω i).1.1) (fun i => (ω i).1.2)}] ≤
        (Measure.pi (fun _ : Fin n => (cpLaw δ j).prod θ))[|sepOff
          (fun x : (Pos d × Pos d) × Θ => x.1.1) (8 * sepB δ.D (grpSize d * n)) sel] := by
  have hsr' : (0 < s ∧ s < d) ∨ s = 0 := hsr.imp id And.left
  have hcp1 : IsProbabilityMeasure (cpLaw δ j) := isProbabilityMeasure_cpLaw hδ j
  -- the key inequality at the centre level, eventually in `n`
  suffices key : ∀ᶠ n : ℕ in atTop, ∀ (sel : Fin n → Prop) [DecidablePred sel],
      Fintype.card {i // sel i} ≤ k →
      ENNReal.ofReal (1 - ε) * Measure.pi (fun _ : Fin n => cpLaw δ j)
          (sepOff (Prod.fst : Pos d × Pos d → Pos d) (8 * sepB δ.D (grpSize d * n)) sel) ≤
        Measure.pi (fun _ : Fin n => cpLaw δ j) {x | IsAllowedCenters d s δ.D δ.ρC δ.ρP
            δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n (fun i => (x i).1) (fun i => (x i).2)} by
    filter_upwards [key] with n hn Θ _ θ _ sel _ hsel
    refine smul_cond_le_cond _ (measurableSet_allowed_fst hsr' _ _ _ _ _ _ _ _ _ n)
      (measurableSet_sepOff (by fun_prop) _ sel) ?_ ?_
    · intro ω hω i l _ _ hil
      exact hω.2.1 i l hil
    · have h1 := pi_prod_setOf_fst (cpLaw δ j) θ (n := n) (fun x => IsAllowedCenters d s δ.D δ.ρC
        δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n (fun i => (x i).1) (fun i => (x i).2))
      have h2 := pi_prod_setOf_fst (cpLaw δ j) θ (n := n) (fun x => x ∈ sepOff
        (Prod.fst : Pos d × Pos d → Pos d) (8 * sepB δ.D (grpSize d * n)) sel)
      have e2 : sepOff (fun x : (Pos d × Pos d) × Θ => x.1.1) (8 * sepB δ.D (grpSize d * n)) sel =
          {ω | (fun i => (ω i).1) ∈ sepOff (Prod.fst : Pos d × Pos d → Pos d)
            (8 * sepB δ.D (grpSize d * n)) sel} := rfl
      rw [e2, h2, h1]
      exact hn sel hsel
  rcases hsr with ⟨hs, hsd⟩ | ⟨rfl, hd⟩
  · -- `s > 0`: deletion ratio and B's conditional allowed probability
    have hd : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at hsd; linarith
      · exact h
    have hm : 1 ≤ grpSize d := by unfold grpSize; split_ifs <;> norm_num
    have hδ' := hδ
    obtain ⟨hρC, hρP, hCs, hPs, hCpos, hC0, hPpos, hP0, -, -, -, -, -, -, -, hCC, -, hDH, -⟩ := hδ'
    obtain ⟨M, hM, hdel⟩ := hCC hs
    obtain ⟨hD, -, -⟩ := hDH hs
    obtain ⟨hj1, hj2⟩ := restr_factor j
    have hnn : ∀ (f : ℝ → ℝ) (ρ : ℝ), (∀ x : Pos d, ‖x‖ < ρ → 0 < f ‖x‖) →
        (∀ x : Pos d, ρ ≤ ‖x‖ → f ‖x‖ = 0) → ∀ x : Pos d, 0 ≤ f ‖x‖ := fun f ρ hp h0 x => by
      rcases lt_or_ge ‖x‖ ρ with h | h
      · exact (hp x h).le
      · exact (h0 x h).ge
    set rC := (1 - 1 / ((j : ℝ) + 2)) * δ.ρC
    set rP := (1 - 1 / ((j : ℝ) + 2)) * δ.ρP
    set Zh := ∫ x in Metric.closedBall (0 : Pos d) (δ.ρC / 2), δ.rC ‖x‖
    have hZh : 0 < Zh := integral_ball_pos (d := d) δ.rC (r := δ.ρC / 2) (by linarith) (by linarith)
      hCs.continuous (hnn _ _ hCpos hC0) hCpos
    have hZC := integral_ball_pos (d := d) δ.rC (r := (1 - 1 / ((j : ℝ) + 2)) * δ.ρC)
      (mul_pos (by linarith) hρC) (by nlinarith)
      hCs.continuous (hnn _ _ hCpos hC0) hCpos
    have hZP := integral_ball_pos (d := d) δ.rP (r := (1 - 1 / ((j : ℝ) + 2)) * δ.ρP)
      (mul_pos (by linarith) hρP) (by nlinarith)
      hPs.continuous (hnn _ _ hPpos hP0) hPpos
    have hZle : Zh ≤ ∫ x in Metric.closedBall (0 : Pos d) rC, δ.rC ‖x‖ :=
      setIntegral_mono_set
        (hCs.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        (ae_of_all _ (hnn _ _ hCpos hC0))
        (Eventually.of_forall (Metric.closedBall_subset_closedBall (by nlinarith)))
    have hM0 : 0 ≤ M := (hnn _ _ hCpos hC0 0).trans (hM 0)
    set c := restrDens (d := d) δ.rC rC
    set p := restrDens (d := d) δ.rP rP
    have hc := isProbDens_restrDens δ.rC hCs.continuous (hnn _ _ hCpos hC0) hZC
    have hp := isProbDens_restrDens δ.rP hPs.continuous (hnn _ _ hPpos hP0) hZP
    have hcM : ∀ x, c x ≤ M / Zh := restrDens_le δ.rC hM hM0 hZh hZle
    have hcs : ∀ x, δ.ρC < ‖x‖ → c x = 0 := restrDens_eq_zero δ.rC (r := rC) (by nlinarith)
    have hps : ∀ x, δ.ρP < ‖x‖ → p x = 0 := restrDens_eq_zero δ.rP (r := rP) (by nlinarith)
    have hMb0 : 0 ≤ M / Zh := div_nonneg hM0 hZh.le
    have := isProbabilityMeasure_densLaw hc
    have := isProbabilityMeasure_densLaw hp
    set μ := (densLaw c).prod (densLaw p)
    have : IsProbabilityMeasure μ := by
      show IsProbabilityMeasure ((densLaw c).prod (densLaw p)); infer_instance
    have hcp : cpLaw δ j = μ := cpLaw_eq_densLaw hδ j
    obtain ⟨-, htend⟩ := ManyBalls.allowed_pos_cond_tendsto_one_ge hd c p hc hp hcM hcs hps hs hD hm
      δ.C₀ hdel δ.R₀ δ.r δ.ρ₄ δ.c₄
    set t : ℝ := min ε 1 / ((k : ℝ) + 1) with htdef
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ht0 : 0 < t := div_pos (lt_min hε one_pos) hk1
    have ht1 : t ≤ 1 := by
      rw [htdef, div_le_one hk1]; linarith [min_le_right ε 1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hx1 : ENNReal.ofReal (1 - t) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
    have hcond : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (1 - t) ≤
        (Measure.pi (fun _ : Fin n => μ))[|
            {ϖ | ∀ i l, i ≠ l → 8 * sepB δ.D (grpSize d * n) < ‖(ϖ i).1 - (ϖ l).1‖}]
          {ϖ | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄ (grpSize d) n
            (fun i => (ϖ i).1) (fun i => (ϖ i).2)} :=
      htend.eventually (Ici_mem_nhds hx1)
    filter_upwards [hcond, eventually_sepQ_sepB_le_t hd hm hMb0 hD ht0] with n hn hq sel _ hsel
    rw [hcp]
    set B := sepB δ.D (grpSize d * n)
    set S := {ϖ : Fin n → Pos d × Pos d | ∀ i l, i ≠ l → 8 * B < ‖(ϖ i).1 - (ϖ l).1‖}
    set A := {ϖ : Fin n → Pos d × Pos d | IsAllowedCenters d s δ.D δ.ρC δ.ρP δ.C₀ δ.R₀ δ.r δ.ρ₄ δ.c₄
      (grpSize d) n (fun i => (ϖ i).1) (fun i => (ϖ i).2)}
    have hB0 : 0 ≤ B := Real.rpow_nonneg (Nat.cast_nonneg _) _
    set q := ENNReal.ofReal (sepQ (M / Zh) d B) with hqdef
    have hqy : ∀ x : Pos d × Pos d, μ {y | ‖y.1 - x.1‖ ≤ 8 * B} ≤ q := by
      intro x
      refine (densLaw_prod_near_le c p hp hcM _ x).trans ?_
      rw [hqdef, volume_closedBall_pos_eq hd x.1 (by positivity), ← ENNReal.ofReal_mul hMb0, sepQ]
    have hSeq : S = sepSet Prod.fst (8 * B) (Fin n) := rfl
    have hSm : MeasurableSet S := measurableSet_sepSet measurable_fst _ _
    have hdel' := pow_mul_pi_sepOff_le μ measurable_fst (8 * B) q hqy sel hsel
    rw [← hSeq] at hdel'
    have hnq : ENNReal.ofReal (1 - t) ≤ 1 - (n : ℝ≥0∞) * q := by
      refine (ENNReal.cancel_of_ne (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
        ENNReal.ofReal_ne_top)).le_tsub_of_add_le_right ?_
      have : (n : ℝ≥0∞) * q ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hq
      calc ENNReal.ofReal (1 - t) + (n : ℝ≥0∞) * q ≤ ENNReal.ofReal (1 - t) + ENNReal.ofReal t := by
            gcongr
        _ = 1 := by
            rw [← ENNReal.ofReal_add (by linarith) ht0.le, sub_add_cancel, ENNReal.ofReal_one]
    have hSA : Measure.pi (fun _ : Fin n => μ) S *
        (Measure.pi (fun _ : Fin n => μ))[|S] A ≤ Measure.pi (fun _ : Fin n => μ) A := by
      rw [cond_apply hSm, ← mul_assoc]
      calc Measure.pi (fun _ : Fin n => μ) S * (Measure.pi (fun _ : Fin n => μ) S)⁻¹ *
            Measure.pi (fun _ : Fin n => μ) (S ∩ A) ≤ 1 * Measure.pi (fun _ : Fin n => μ) (S ∩ A) := by
            gcongr; exact ENNReal.mul_inv_le_one _
        _ ≤ _ := by rw [one_mul]; exact measure_mono inter_subset_right
    have hpow : ENNReal.ofReal (1 - ε) ≤ ENNReal.ofReal (1 - t) ^ (k + 1) := by
      rw [← ENNReal.ofReal_pow (by linarith)]
      exact ENNReal.ofReal_le_ofReal (one_sub_le_pow_one_sub hε k)
    calc ENNReal.ofReal (1 - ε) * Measure.pi (fun _ : Fin n => μ) (sepOff Prod.fst (8 * B) sel)
        ≤ ENNReal.ofReal (1 - t) ^ (k + 1) *
            Measure.pi (fun _ : Fin n => μ) (sepOff Prod.fst (8 * B) sel) := by gcongr
      _ = ENNReal.ofReal (1 - t) * (ENNReal.ofReal (1 - t) ^ k *
            Measure.pi (fun _ : Fin n => μ) (sepOff Prod.fst (8 * B) sel)) := by ring
      _ ≤ (Measure.pi (fun _ : Fin n => μ))[|S] A * ((1 - (n : ℝ≥0∞) * q) ^ k *
            Measure.pi (fun _ : Fin n => μ) (sepOff Prod.fst (8 * B) sel)) := by gcongr
      _ ≤ (Measure.pi (fun _ : Fin n => μ))[|S] A * Measure.pi (fun _ : Fin n => μ) S := by
            gcongr
      _ ≤ Measure.pi (fun _ : Fin n => μ) A := by rw [mul_comm]; exact hSA
  · -- `s = 0`: the allowed probability tends to one
    have hx1 : ENNReal.ofReal (1 - ε) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
    filter_upwards [(allowed_zero_tendsto hd hδ j).eventually (Ici_mem_nhds hx1)] with n hn sel _ _
    calc ENNReal.ofReal (1 - ε) * Measure.pi (fun _ : Fin n => cpLaw δ j) _
        ≤ ENNReal.ofReal (1 - ε) * 1 := by gcongr; exact prob_le_one
      _ ≤ _ := by rw [mul_one]; exact hn

section SepOffProd

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

/-- `sepOff` is a product set in the coordinates (selected, unselected): appended for Fiii5 (5a),
the body is the `hset` step of `pi_sepOff`. -/
theorem sepOff_eq_preimage (g : α → E) (δ : ℝ) {n : ℕ} (sel : Fin n → Prop) [DecidablePred sel] :
    sepOff g δ sel = (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => α) sel) ⁻¹'
      (univ ×ˢ sepSet g δ {i // ¬ sel i}) := by
  ext ϖ
  simp only [sepOff, sepSet, mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, true_and,
    MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  constructor
  · intro h i l hil
    exact h i l i.2 l.2 (fun h' => hil (Subtype.ext h'))
  · intro h i l hi hl hil
    exact h ⟨i, hi⟩ ⟨l, hl⟩ (fun h' => hil (congrArg Subtype.val h'))

end SepOffProd

end KineticRiesz.Impl.LaneC.FailIII
