module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# th:round, node TR10a (part): insertion and deletion ratio for a pairwise compatibility relation

Source l.6973-6977: each newly inserted pair is excluded with probability at most `δ_N` given the
previous pairs, and "deleting `j` pairs bounds the ratio as before by `(1-δ_N)^{-j}`".
The th:round compatibility is "the broken lines of two pairs stay `8B` apart at all mesh times",
a symmetric measurable relation `R` on pair parameters that is not a single-coordinate distance, so
B's `Impl.Deletion` (`sepSet g δ`, `sep_succ_ge`, `sep_add_ge`, `pow_le_sep`) is restated for a
relation. REUSE WITH PROVENANCE: route and proof bodies follow B's staged `KineticRiesz.Impl.Deletion`
(R-batch staged, lane B), with `δ < ‖g x - g y‖` replaced by `R x y`. Per-pair exclusions (grid
faces, compact exhaustion) are absorbed by conditioning the single-pair law. Mathlib-only,
unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- Pairwise compatibility of a configuration of pair parameters under a relation `R`
(e.g. "the broken lines of the two pairs stay `8B` apart at all mesh times"). -/
@[expose] def relSepSet (R : α → α → Prop) (ι : Type*) : Set (ι → α) :=
  {ϖ | ∀ i j, i ≠ j → R (ϖ i) (ϖ j)}

theorem measurableSet_relSepSet {R : α → α → Prop} (hR : MeasurableSet {p : α × α | R p.1 p.2})
    (ι : Type*) [Countable ι] : MeasurableSet (relSepSet R ι) := by
  have : relSepSet R ι = ⋂ i, ⋂ j, {ϖ : ι → α | i ≠ j → R (ϖ i) (ϖ j)} := by
    ext ϖ; simp [relSepSet]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, forall_const]
    show MeasurableSet {ϖ : ι → α | R (ϖ i) (ϖ j)}
    have hf : Measurable fun ϖ : ι → α => (ϖ i, ϖ j) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact measurableSet_preimage hf hR

omit [MeasurableSpace α] in
theorem relSepSet_fin_zero (R : α → α → Prop) : relSepSet R (Fin 0) = Set.univ := by
  ext ϖ; simp only [Set.mem_univ, iff_true]; intro i; exact i.elim0

omit [MeasurableSpace α] in
theorem insertNth_mem_relSepSet {R : α → α → Prop} (hsymm : ∀ x y, R x y → R y x) {n : ℕ}
    (i : Fin (n + 1)) {y : α} {a : Fin n → α} (ha : a ∈ relSepSet R (Fin n)) (hy : ∀ j, R y (a j)) :
    (Fin.insertNth i y a : Fin (n + 1) → α) ∈ relSepSet R (Fin (n + 1)) := by
  intro k l hkl
  rcases Fin.eq_self_or_eq_succAbove i k with hk | ⟨k, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove i l with hl | ⟨l, rfl⟩
  · exact absurd (hk.trans hl.symm) hkl
  · subst hk; simpa using hy l
  · subst hl; simpa using hsymm _ _ (hy k)
  · have : k ≠ l := fun h => hkl (h ▸ rfl)
    simpa using ha k l this

/-- A new pair compatible with `n` given ones has probability `≥ 1 - n q`. -/
theorem one_sub_le_measure_rel (μ : Measure α) [IsProbabilityMeasure μ] (R : α → α → Prop)
    (q : ℝ≥0∞) (hq : ∀ x, μ {y | ¬ R y x} ≤ q) {n : ℕ} (b : Fin n → α) :
    1 - n * q ≤ μ {x | ∀ j, R x (b j)} := by
  set F := {x | ∀ j, R x (b j)}
  have hc : Fᶜ ⊆ ⋃ j, {y | ¬ R y (b j)} := by
    intro x hx
    simp only [F, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
    simpa using hx
  have h1 : μ Fᶜ ≤ n * q := by
    calc μ Fᶜ ≤ μ (⋃ j, {y | ¬ R y (b j)}) := measure_mono hc
      _ ≤ ∑ j, μ {y | ¬ R y (b j)} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin n, q := Finset.sum_le_sum fun j _ => hq (b j)
      _ = n * q := by simp
  have h2 : 1 ≤ μ F + μ Fᶜ := by
    calc (1 : ℝ≥0∞) = μ (F ∪ Fᶜ) := by simp
      _ ≤ μ F + μ Fᶜ := measure_union_le _ _
  calc 1 - n * q ≤ 1 - μ Fᶜ := tsub_le_tsub_left h1 _
    _ ≤ μ F := tsub_le_iff_right.2 h2

/-- Insertion step (source l.6973-6976, after B's `Deletion.sep_succ_ge`). -/
theorem relSep_succ_ge (μ : Measure α) [IsProbabilityMeasure μ] {R : α → α → Prop}
    (hR : MeasurableSet {p : α × α | R p.1 p.2}) (hsymm : ∀ x y, R x y → R y x)
    (q : ℝ≥0∞) (hq : ∀ x, μ {y | ¬ R y x} ≤ q) (n : ℕ) :
    (1 - n * q) * Measure.pi (fun _ : Fin n => μ) (relSepSet R (Fin n)) ≤
      Measure.pi (fun _ : Fin (n + 1) => μ) (relSepSet R (Fin (n + 1))) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)
  set π := Measure.pi (fun _ : Fin n => μ)
  have hS := measurableSet_relSepSet hR (Fin (n + 1))
  rw [← hmp.symm.measure_preimage hS.nullMeasurableSet]
  set T : Set (α × (Fin n → α)) :=
    {p | p.2 ∈ relSepSet R (Fin n) ∧ ∀ j, R p.1 (p.2 j)} with hTdef
  have hT : MeasurableSet T := by
    refine (measurable_snd (measurableSet_relSepSet hR (Fin n))).inter
      (?_ : MeasurableSet {p : α × (Fin n → α) | ∀ j, R p.1 (p.2 j)})
    have : {p : α × (Fin n → α) | ∀ j, R p.1 (p.2 j)} = ⋂ j, {p | R p.1 (p.2 j)} := by ext; simp
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    have hf : Measurable fun p : α × (Fin n → α) => (p.1, p.2 j) :=
      measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
    exact measurableSet_preimage hf hR
  have hsub : T ⊆ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) (Fin.last n)).symm ⁻¹'
      relSepSet R (Fin (n + 1)) := by
    rintro ⟨y, a⟩ ⟨ha, hy⟩
    have := insertNth_mem_relSepSet hsymm (Fin.last n) ha hy
    simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact this
  refine le_trans ?_ (measure_mono hsub)
  change (1 - n * q) * π (relSepSet R (Fin n)) ≤ (μ.prod π) T
  rw [Measure.prod_apply_symm hT, ← lintegral_indicator_const (measurableSet_relSepSet hR (Fin n))]
  refine lintegral_mono fun b => ?_
  by_cases hb : b ∈ relSepSet R (Fin n)
  · rw [Set.indicator_of_mem hb]
    refine (one_sub_le_measure_rel μ R q hq b).trans (measure_mono ?_)
    intro x hx
    exact ⟨hb, hx⟩
  · rw [Set.indicator_of_notMem hb]
    exact bot_le

/-- Deletion ratio (source l.6976-6977, "deleting `j` pairs bounds the ratio as before by
`(1-δ_N)^{-j}`"): `(1 - (n+k) q)^k P(Sep_n) ≤ P(Sep_{n+k})`. -/
theorem relSep_add_ge (μ : Measure α) [IsProbabilityMeasure μ] {R : α → α → Prop}
    (hR : MeasurableSet {p : α × α | R p.1 p.2}) (hsymm : ∀ x y, R x y → R y x)
    (q : ℝ≥0∞) (hq : ∀ x, μ {y | ¬ R y x} ≤ q) (n k : ℕ) :
    (1 - ((n + k : ℕ) : ℝ≥0∞) * q) ^ k * Measure.pi (fun _ : Fin n => μ) (relSepSet R (Fin n)) ≤
      Measure.pi (fun _ : Fin (n + k) => μ) (relSepSet R (Fin (n + k))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmono : (1 - ((n + (k + 1) : ℕ) : ℝ≥0∞) * q) ≤ 1 - ((n + k : ℕ) : ℝ≥0∞) * q := by
      refine tsub_le_tsub_left (mul_le_mul_left ?_ _) _
      exact_mod_cast (by omega : n + k ≤ n + (k + 1))
    have hmono' : (1 - ((n + (k + 1) : ℕ) : ℝ≥0∞) * q) ^ k ≤
        (1 - ((n + k : ℕ) : ℝ≥0∞) * q) ^ k := pow_le_pow_left' hmono k
    calc (1 - ((n + (k + 1) : ℕ) : ℝ≥0∞) * q) ^ (k + 1) *
          Measure.pi (fun _ : Fin n => μ) (relSepSet R (Fin n))
        ≤ (1 - ((n + k : ℕ) : ℝ≥0∞) * q) * ((1 - ((n + k : ℕ) : ℝ≥0∞) * q) ^ k *
          Measure.pi (fun _ : Fin n => μ) (relSepSet R (Fin n))) := by
          rw [pow_succ, mul_comm _ (1 - ((n + (k + 1) : ℕ) : ℝ≥0∞) * q), mul_assoc]
          gcongr
      _ ≤ (1 - ((n + k : ℕ) : ℝ≥0∞) * q) *
          Measure.pi (fun _ : Fin (n + k) => μ) (relSepSet R (Fin (n + k))) := by gcongr
      _ ≤ _ := relSep_succ_ge μ hR hsymm q hq (n + k)

/-- Positivity of the compatibility event: `(1 - n q)^n ≤ P(Sep_n)`. -/
theorem pow_le_relSep (μ : Measure α) [IsProbabilityMeasure μ] {R : α → α → Prop}
    (hR : MeasurableSet {p : α × α | R p.1 p.2}) (hsymm : ∀ x y, R x y → R y x)
    (q : ℝ≥0∞) (hq : ∀ x, μ {y | ¬ R y x} ≤ q) (n : ℕ) :
    (1 - (n : ℝ≥0∞) * q) ^ n ≤ Measure.pi (fun _ : Fin n => μ) (relSepSet R (Fin n)) := by
  have h := relSep_add_ge μ hR hsymm q hq 0 n
  simp only [relSepSet_fin_zero, measure_univ, mul_one] at h
  rwa [Nat.zero_add] at h

end KineticRiesz.Impl.LaneG.Round
