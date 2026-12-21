module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import KineticRiesz.Frozen.LaneH.ParamLaw
public import KineticRiesz.Frozen.LaneH.IsProbDens
public import KineticRiesz.Frozen.Shared.rieszPotential
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import KineticRiesz.Impl.Deletion

/-!
# lem:gavg chain node G3 (eq:centE, l.7696-7721), Lane H helper: abstract part

Comparison of integrals under a density upper bound, pair marginals of product measures, and the
`L²` law of large numbers for pair averages under almost-product four-point marginals.
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneH.CentE

variable {γ : Type*} [MeasurableSpace γ]

/-- If `ν ≤ (1 + e) ρ` for probability measures and `|f| ≤ M`, then the integrals of `f` differ by
at most `2 e M`. -/
lemma abs_integral_sub_le_of_le_smul {ν ρ : Measure γ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] {e : ℝ} (he : 0 ≤ e) (hle : ν ≤ ENNReal.ofReal (1 + e) • ρ)
    {f : γ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂ν - ∫ x, f x ∂ρ| ≤ 2 * e * M := by
  have hc : ENNReal.ofReal (1 + e) ≠ ∞ := ENNReal.ofReal_ne_top
  have hcr : (ENNReal.ofReal (1 + e)).toReal = 1 + e := ENNReal.toReal_ofReal (by linarith)
  have hint : ∀ (μ : Measure γ) [IsFiniteMeasure μ] (g : γ → ℝ), Measurable g →
      (∀ x, |g x| ≤ 2 * M) → Integrable g μ := fun μ _ g hg hgM =>
    Integrable.of_bound hg.aestronglyMeasurable (2 * M)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hgM x)
  -- the comparison for a nonnegative function bounded by `2M`
  have hcmp : ∀ g : γ → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 2 * M) →
      ∫ x, g x ∂ν ≤ (1 + e) * ∫ x, g x ∂ρ := by
    intro g hg h0 h1
    have hgM : ∀ x, |g x| ≤ 2 * M := fun x => by rw [abs_of_nonneg (h0 x)]; exact h1 x
    calc ∫ x, g x ∂ν ≤ ∫ x, g x ∂(ENNReal.ofReal (1 + e) • ρ) :=
          integral_mono_measure hle (ae_of_all _ h0) ((hint ρ g hg hgM).smul_measure hc)
      _ = (1 + e) * ∫ x, g x ∂ρ := by rw [integral_smul_measure, hcr, smul_eq_mul]
  have hfi : ∀ (μ : Measure γ) [IsFiniteMeasure μ], Integrable f μ := fun μ _ =>
    hint μ f hf fun x => by linarith [hM x, abs_nonneg (f x)]
  have hlo : ∀ x, -M ≤ f x := fun x => by linarith [neg_abs_le (f x), hM x]
  have hhi : ∀ x, f x ≤ M := fun x => le_trans (le_abs_self _) (hM x)
  have h1 := hcmp (fun x => f x + M) (hf.add_const M) (fun x => by linarith [hlo x])
    (fun x => by linarith [hhi x])
  have h2 := hcmp (fun x => M - f x) (measurable_const.sub hf) (fun x => by linarith [hhi x])
    (fun x => by linarith [hlo x])
  rw [integral_add (hfi ν) (integrable_const M), integral_add (hfi ρ) (integrable_const M),
    integral_const, integral_const] at h1
  rw [integral_sub (integrable_const M) (hfi ν), integral_sub (integrable_const M) (hfi ρ),
    integral_const, integral_const] at h2
  simp only [probReal_univ, one_smul] at h1 h2
  have hb : |∫ x, f x ∂ρ| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := ρ) (C := M)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
    simpa [Real.norm_eq_abs] using this
  rw [abs_le] at hb ⊢
  constructor <;> nlinarith

variable {β : Type*} [MeasurableSpace β]

/-- Two distinct coordinates of an i.i.d. vector have law `ρ ⊗ ρ`. -/
lemma pi_map_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Measure β) [IsProbabilityMeasure ρ]
    {i j : ι} (hij : i ≠ j) :
    (Measure.pi fun _ : ι => ρ).map (fun x => (x i, x j)) = ρ.prod ρ := by
  have hind : iIndepFun (fun i (x : ι → β) => x i) (Measure.pi fun _ : ι => ρ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hev : ∀ k : ι, (Measure.pi fun _ : ι => ρ).map (fun x => x k) = ρ := fun k => by
    have := Measure.pi_map_eval (μ := fun _ : ι => ρ) k
    simp only [measure_univ, Finset.prod_const_one, one_smul] at this
    exact this
  rw [(hind.indepFun hij).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable, hev, hev]

/-- Functions of two disjoint coordinate pairs of an i.i.d. vector are independent. -/
lemma integral_pi_mul_pairs {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Measure β)
    [IsProbabilityMeasure ρ] {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) {F G : β × β → ℝ} (hF : Measurable F) (hG : Measurable G) :
    ∫ x, F (x i, x j) * G (x k, x l) ∂(Measure.pi fun _ : ι => ρ) =
      (∫ y, F y ∂(ρ.prod ρ)) * ∫ y, G y ∂(ρ.prod ρ) := by
  have hind : iIndepFun (fun i (x : ι → β) => x i) (Measure.pi fun _ : ι => ρ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have h2 := (hind.indepFun_prodMk_prodMk (fun i => measurable_pi_apply i) i j k l hik hil hjk hjl)
  have hm : ∀ a b : ι, Measurable (fun x : ι → β => (x a, x b)) := fun a b =>
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have := h2.integral_comp_mul_comp (f := F) (g := G) (hm i j).aemeasurable (hm k l).aemeasurable
    hF.aestronglyMeasurable hG.aestronglyMeasurable
  simp only [Function.comp_def, Pi.mul_apply] at this
  rw [this, ← integral_map (hm i j).aemeasurable hF.aestronglyMeasurable,
    ← integral_map (hm k l).aemeasurable hG.aestronglyMeasurable, pi_map_pair ρ hij,
    pi_map_pair ρ hkl]

/-- Two ordered pairs of indices with four distinct entries. -/
abbrev Disj4 {L : ℕ} (p q : Fin L × Fin L) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- At most `4L` ordered pairs share an index with a given pair. -/
lemma card_filter_not_disj4_le {L : ℕ} (p : Fin L × Fin L) :
    ((Finset.univ : Finset (Fin L)).offDiag.filter (fun q => ¬ Disj4 p q)).card ≤ 4 * L := by
  have hsub : (Finset.univ : Finset (Fin L)).offDiag.filter (fun q => ¬ Disj4 p q) ⊆
      ({p.1, p.2} ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ {p.1, p.2}) := by
    intro q hq
    simp only [Finset.mem_filter, not_and_or, not_not] at hq
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, and_true, true_and]
    rcases hq.2 with h | h | h | h <;> simp [h]
  have h2 : ({p.1, p.2} : Finset (Fin L)).card ≤ 2 := Finset.card_le_two
  calc _ ≤ (({p.1, p.2} ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ ({p.1, p.2} : Finset (Fin L)))).card :=
        Finset.card_le_card hsub
    _ ≤ ({p.1, p.2} ×ˢ Finset.univ).card + (Finset.univ ×ˢ ({p.1, p.2} : Finset (Fin L))).card :=
        Finset.card_union_le _ _
    _ ≤ 4 * L := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        nlinarith

/-- The four-point comparison for one term of the expanded square. -/
lemma abs_integral_pair_mul_le {L : ℕ} (ρ : Measure β) [IsProbabilityMeasure ρ]
    (π : Measure (Fin L → β)) [IsProbabilityMeasure π] {e : ℝ} (he : 0 ≤ e)
    (h4 : ∀ a : Fin 4 → Fin L, Function.Injective a →
      π.map (fun ϖ m => ϖ (a m)) ≤ ENNReal.ofReal (1 + e) • Measure.pi fun _ : Fin 4 => ρ)
    {Kc : β × β → ℝ} (hK : Measurable Kc) {M : ℝ} (hM : ∀ y, |Kc y| ≤ M)
    (h0 : ∫ y, Kc y ∂(ρ.prod ρ) = 0) {p q : Fin L × Fin L} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    (hpq : Disj4 p q) :
    |∫ ϖ, Kc (ϖ p.1, ϖ p.2) * Kc (ϖ q.1, ϖ q.2) ∂π| ≤ 2 * e * M ^ 2 := by
  obtain ⟨h11, h12, h21, h22⟩ := hpq
  set a : Fin 4 → Fin L := ![p.1, p.2, q.1, q.2] with ha
  have hinj : Function.Injective a := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [a, eq_comm]
  have hmeas : Measurable (fun ϖ : Fin L → β => fun m => ϖ (a m)) :=
    measurable_pi_iff.2 fun m => measurable_pi_apply (a m)
  set F : (Fin 4 → β) → ℝ := fun y => Kc (y 0, y 1) * Kc (y 2, y 3) with hFdef
  have hF : Measurable F :=
    (hK.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).mul
      (hK.comp ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)))
  have hFM : ∀ y, |F y| ≤ M * M := fun y => by
    have h1 := hM (y 0, y 1)
    have h2 := hM (y 2, y 3)
    simp only [hFdef, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
  have hcomp : ∫ ϖ, Kc (ϖ p.1, ϖ p.2) * Kc (ϖ q.1, ϖ q.2) ∂π =
      ∫ y, F y ∂(π.map fun ϖ m => ϖ (a m)) := by
    rw [integral_map hmeas.aemeasurable hF.aestronglyMeasurable]
    simp [hFdef, a]
  have hprod : ∫ y, F y ∂(Measure.pi fun _ : Fin 4 => ρ) = 0 := by
    rw [hFdef, integral_pi_mul_pairs ρ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hK hK, h0, zero_mul]
  have := abs_integral_sub_le_of_le_smul he (h4 a hinj) hF hFM
  rw [hprod, sub_zero] at this
  rw [hcomp, sq]
  linarith

/-- One-`L` bound for the second moment of the centred pair average. -/
lemma integral_sq_pairAvg_le {L : ℕ} (hL : 1 ≤ L) (ρ : Measure β) [IsProbabilityMeasure ρ]
    (π : Measure (Fin L → β)) [IsProbabilityMeasure π] {e : ℝ} (he : 0 ≤ e)
    (h4 : ∀ a : Fin 4 → Fin L, Function.Injective a →
      π.map (fun ϖ m => ϖ (a m)) ≤ ENNReal.ofReal (1 + e) • Measure.pi fun _ : Fin 4 => ρ)
    {K : β × β → ℝ} (hK : Measurable K) {M : ℝ} (hM : ∀ y, |K y| ≤ M) :
    ∫ ϖ, (((L : ℝ) ^ 2)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, K (ϖ p.1, ϖ p.2) -
        ∫ y, K y ∂(ρ.prod ρ)) ^ 2 ∂π ≤
      16 * e * M ^ 2 + 32 * M ^ 2 / L + 2 * M ^ 2 / L ^ 2 := by
  have : Nonempty β := nonempty_of_isProbabilityMeasure ρ
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM (Classical.arbitrary _))
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  set I := ∫ y, K y ∂(ρ.prod ρ) with hIdef
  have hI : |I| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := ρ.prod ρ) (C := M)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
    simpa [Real.norm_eq_abs] using this
  have hKint : Integrable K (ρ.prod ρ) := Integrable.of_bound hK.aestronglyMeasurable M
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  set Kc : β × β → ℝ := fun y => K y - I with hKcdef
  have hKc : Measurable Kc := hK.sub_const I
  have hKcM : ∀ y, |Kc y| ≤ 2 * M := fun y => by
    have := hM y
    simp only [hKcdef]
    rw [abs_le] at this hI ⊢
    constructor <;> linarith
  have h0 : ∫ y, Kc y ∂(ρ.prod ρ) = 0 := by
    simp only [hKcdef]
    rw [integral_sub hKint (integrable_const I), integral_const, probReal_univ, one_smul,
      sub_self]
  set S := (Finset.univ : Finset (Fin L)).offDiag with hSdef
  have hScard : (S.card : ℝ) = (L : ℝ) ^ 2 - L := by
    rw [hSdef, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.le_mul_self L), Nat.cast_mul]
    ring
  have hScard' : (S.card : ℝ) ≤ (L : ℝ) ^ 2 := by rw [hScard]; linarith
  have hmp : ∀ p : Fin L × Fin L, Measurable fun ϖ : Fin L → β => Kc (ϖ p.1, ϖ p.2) := fun p =>
    hKc.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))
  set A : (Fin L → β) → ℝ := fun ϖ => ∑ p ∈ S, Kc (ϖ p.1, ϖ p.2) with hAdef
  have hAm : Measurable A := Finset.measurable_sum _ fun p _ => hmp p
  have hAb : ∀ ϖ, |A ϖ| ≤ S.card * (2 * M) := fun ϖ => by
    calc |A ϖ| ≤ ∑ p ∈ S, |Kc (ϖ p.1, ϖ p.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S, 2 * M := Finset.sum_le_sum fun p _ => hKcM _
      _ = S.card * (2 * M) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hA2int : Integrable (fun ϖ => A ϖ ^ 2) π :=
    Integrable.of_bound (hAm.pow_const 2).aestronglyMeasurable ((S.card * (2 * M)) ^ 2)
      (ae_of_all _ fun ϖ => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hAb ϖ) 2)
  -- pointwise identity and the square bound
  have hpt : ∀ ϖ : Fin L → β,
      (((L : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, K (ϖ p.1, ϖ p.2) - I) = ((L : ℝ) ^ 2)⁻¹ * A ϖ - I / L := by
    intro ϖ
    have hsum : ∑ p ∈ S, K (ϖ p.1, ϖ p.2) = A ϖ + S.card * I := by
      simp only [hAdef, hKcdef, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum, hScard]
    field_simp
    ring
  have hle1 : ∫ ϖ, (((L : ℝ) ^ 2)⁻¹ * ∑ p ∈ S, K (ϖ p.1, ϖ p.2) - I) ^ 2 ∂π ≤
      ∫ ϖ, (2 * (((L : ℝ) ^ 2)⁻¹ ^ 2 * A ϖ ^ 2) + 2 * (I / L) ^ 2) ∂π := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (((hA2int.const_mul _).const_mul 2).add (integrable_const _)) (ae_of_all _ fun ϖ => ?_)
    simp only
    rw [hpt ϖ]
    nlinarith [sq_nonneg (((L : ℝ) ^ 2)⁻¹ * A ϖ + I / L)]
  rw [integral_add ((hA2int.const_mul _).const_mul 2) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hle1
  -- expansion of the square
  have hprodint : ∀ p q : Fin L × Fin L,
      Integrable (fun ϖ : Fin L → β => Kc (ϖ p.1, ϖ p.2) * Kc (ϖ q.1, ϖ q.2)) π := fun p q =>
    Integrable.of_bound ((hmp p).mul (hmp q)).aestronglyMeasurable ((2 * M) * (2 * M))
      (ae_of_all _ fun ϖ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hKcM _) (hKcM _) (abs_nonneg _) (by linarith))
  have hexp : ∫ ϖ, A ϖ ^ 2 ∂π =
      ∑ p ∈ S, ∑ q ∈ S, ∫ ϖ, Kc (ϖ p.1, ϖ p.2) * Kc (ϖ q.1, ϖ q.2) ∂π := by
    have : (fun ϖ => A ϖ ^ 2) =
        fun ϖ => ∑ p ∈ S, ∑ q ∈ S, Kc (ϖ p.1, ϖ p.2) * Kc (ϖ q.1, ϖ q.2) := by
      ext ϖ; simp only [hAdef, sq, Finset.sum_mul_sum]
    rw [this, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hprodint p q]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => hprodint p q]
  have hterm : ∀ p ∈ S, ∀ q ∈ S, ∫ ϖ, Kc (ϖ p.1, ϖ p.2) * Kc (ϖ q.1, ϖ q.2) ∂π ≤
      2 * e * (2 * M) ^ 2 + (if Disj4 p q then 0 else (2 * M) ^ 2) := by
    intro p hp q hq
    have hp' : p.1 ≠ p.2 := (Finset.mem_offDiag.1 hp).2.2
    have hq' : q.1 ≠ q.2 := (Finset.mem_offDiag.1 hq).2.2
    by_cases hd : Disj4 p q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hd), add_zero]
      exact le_trans (le_abs_self _) (abs_integral_pair_mul_le ρ π he h4 hKc hKcM h0 hp' hq' hd)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
      have hb := norm_integral_le_of_norm_le_const (μ := π) (C := (2 * M) ^ 2)
        (f := fun ϖ : Fin L → β => Kc (ϖ p.1, ϖ p.2) * Kc (ϖ q.1, ϖ q.2))
        (ae_of_all _ fun ϖ => by
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul (hKcM _) (hKcM _) (abs_nonneg _) (by linarith))
      simp only [probReal_univ, mul_one, Real.norm_eq_abs] at hb
      have : 0 ≤ 2 * e * (2 * M) ^ 2 := by positivity
      linarith [le_abs_self (∫ ϖ, Kc (ϖ p.1, ϖ p.2) * Kc (ϖ q.1, ϖ q.2) ∂π)]
  have hinner : ∀ p ∈ S, ∑ q ∈ S, (2 * e * (2 * M) ^ 2 + (if Disj4 p q then 0 else (2 * M) ^ 2))
      ≤ (L : ℝ) ^ 2 * (8 * e * M ^ 2) + 4 * L * (4 * M ^ 2) := by
    intro p _
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite, Finset.sum_const_zero,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, zero_add]
    have hc : ((S.filter fun q => ¬ Disj4 p q).card : ℝ) ≤ 4 * L := by
      exact_mod_cast card_filter_not_disj4_le p
    have h8 : 0 ≤ 8 * e * M ^ 2 := by positivity
    have h4' : 0 ≤ 4 * M ^ 2 := by positivity
    calc (S.card : ℝ) * (2 * e * (2 * M) ^ 2) + ((S.filter fun q => ¬ Disj4 p q).card : ℝ) *
          (2 * M) ^ 2 = (S.card : ℝ) * (8 * e * M ^ 2) +
            ((S.filter fun q => ¬ Disj4 p q).card : ℝ) * (4 * M ^ 2) := by ring
      _ ≤ (L : ℝ) ^ 2 * (8 * e * M ^ 2) + 4 * L * (4 * M ^ 2) := by gcongr
  have hX : ∫ ϖ, A ϖ ^ 2 ∂π ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 * (8 * e * M ^ 2) + 4 * L * (4 * M ^ 2)) := by
    rw [hexp]
    calc _ ≤ ∑ p ∈ S, ∑ q ∈ S, (2 * e * (2 * M) ^ 2 + (if Disj4 p q then 0 else (2 * M) ^ 2)) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm p hp q hq
      _ ≤ ∑ _p ∈ S, ((L : ℝ) ^ 2 * (8 * e * M ^ 2) + 4 * L * (4 * M ^ 2)) :=
          Finset.sum_le_sum hinner
      _ = S.card * ((L : ℝ) ^ 2 * (8 * e * M ^ 2) + 4 * L * (4 * M ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hI2 : I ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hI 2
  have hfin : 2 * (((L : ℝ) ^ 2)⁻¹ ^ 2 * ∫ ϖ, A ϖ ^ 2 ∂π) + 2 * (I / L) ^ 2 ≤
      16 * e * M ^ 2 + 32 * M ^ 2 / L + 2 * M ^ 2 / L ^ 2 := by
    have hc : 0 ≤ ((L : ℝ) ^ 2)⁻¹ ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hX hc
    have h2 : ((L : ℝ) ^ 2)⁻¹ ^ 2 *
        ((L : ℝ) ^ 2 * ((L : ℝ) ^ 2 * (8 * e * M ^ 2) + 4 * L * (4 * M ^ 2))) =
          8 * e * M ^ 2 + 16 * M ^ 2 / L := by
      field_simp; ring
    have h3 : (I / L) ^ 2 ≤ M ^ 2 / L ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right hI2 (by positivity)
    rw [h2] at h1
    have : 32 * M ^ 2 / L = 2 * (16 * M ^ 2 / L) := by ring
    have : 2 * M ^ 2 / L ^ 2 = 2 * (M ^ 2 / L ^ 2) := by ring
    linarith
  linarith

lemma smul_le_smul_of_le {μ : Measure γ} {a b : ℝ≥0∞} (h : a ≤ b) : a • μ ≤ b • μ := by
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_left h _

/-- **The `L²` law for pair averages** under almost-product four-point marginals at distinct
indices (quantifiers as in the deletion bound: `∀ ε > 0, ∀ᶠ L`). -/
theorem tendsto_integral_sq_pairAvg (ρ : Measure β) [IsProbabilityMeasure ρ]
    (π : (L : ℕ) → Measure (Fin L → β)) (hπ : ∀ L, IsProbabilityMeasure (π L) ∨ π L = 0)
    (h4 : ∀ ε > 0, ∀ᶠ L in atTop, ∀ a : Fin 4 → Fin L, Function.Injective a →
      (π L).map (fun ϖ m => ϖ (a m)) ≤ ENNReal.ofReal (1 + ε) • Measure.pi fun _ : Fin 4 => ρ)
    {K : β × β → ℝ} (hK : Measurable K) {M : ℝ} (hM : ∀ y, |K y| ≤ M) :
    Tendsto (fun L : ℕ => ∫ ϖ, (((L : ℝ) ^ 2)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, K (ϖ p.1, ϖ p.2) -
          ∫ y, K y ∂(ρ.prod ρ)) ^ 2 ∂(π L)) atTop (𝓝 0) := by
  have : Nonempty β := nonempty_of_isProbabilityMeasure ρ
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM (Classical.arbitrary _))
  have h1 : Tendsto (fun L : ℕ => 1 / (L : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hr : Tendsto (fun L : ℕ => 32 * M ^ 2 * (1 / (L : ℝ)) + 2 * M ^ 2 * (1 / (L : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    have := (h1.const_mul (32 * M ^ 2)).add ((h1.pow 2).const_mul (2 * M ^ 2))
    simpa using this
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun L =>
    lt_of_lt_of_le ha (integral_nonneg fun _ => sq_nonneg _), fun b hb => ?_⟩
  set ε : ℝ := b / (4 * (16 * M ^ 2 + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεb : 16 * ε * M ^ 2 < b / 2 := by
    rw [hεdef]
    have h16 : 0 < 16 * M ^ 2 + 1 := by positivity
    rw [show 16 * (b / (4 * (16 * M ^ 2 + 1))) * M ^ 2 = b / 4 * (16 * M ^ 2 / (16 * M ^ 2 + 1))
      by field_simp]
    have : 16 * M ^ 2 / (16 * M ^ 2 + 1) < 1 := (div_lt_one h16).2 (by linarith)
    nlinarith
  filter_upwards [h4 ε hε, eventually_ge_atTop 1, hr.eventually (gt_mem_nhds (half_pos hb))]
    with L hL4 hL1 hLr
  rcases hπ L with hp | hz
  · have hb' := integral_sq_pairAvg_le hL1 ρ (π L) hε.le hL4 hK hM
    have : 32 * M ^ 2 / (L : ℝ) + 2 * M ^ 2 / (L : ℝ) ^ 2 =
        32 * M ^ 2 * (1 / (L : ℝ)) + 2 * M ^ 2 * (1 / (L : ℝ)) ^ 2 := by ring
    linarith
  · rw [hz, integral_zero_measure]; exact hb

/-! ### Exchangeability of the parameter law and distinct-index marginals -/

section Param

open KineticRiesz.LaneH KineticRiesz.LaneG

/-- Reindexing a configuration by a permutation, as a measurable equivalence. -/
@[expose] def permEquiv {X : Type*} [MeasurableSpace X] {L : ℕ} (σ : Equiv.Perm (Fin L)) :
    (Fin L → X) ≃ᵐ (Fin L → X) where
  toFun ϖ := ϖ ∘ σ
  invFun ϖ := ϖ ∘ σ.symm
  left_inv ϖ := by ext i; simp
  right_inv ϖ := by ext i; simp
  measurable_toFun := measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  measurable_invFun := measurable_pi_iff.2 fun i => measurable_pi_apply (σ.symm i)

lemma permEquiv_apply {X : Type*} [MeasurableSpace X] {L : ℕ} (σ : Equiv.Perm (Fin L))
    (ϖ : Fin L → X) : permEquiv σ ϖ = ϖ ∘ σ := rfl

/-- An i.i.d. product law is invariant under reindexing. -/
lemma pi_map_permEquiv {X : Type*} [MeasurableSpace X] {L : ℕ} (μ : Measure X) [SigmaFinite μ]
    (σ : Equiv.Perm (Fin L)) :
    (Measure.pi fun _ : Fin L => μ).map (permEquiv σ) = Measure.pi fun _ : Fin L => μ := by
  symm
  refine Measure.pi_eq fun t ht => ?_
  rw [Measure.map_apply (permEquiv σ).measurable (MeasurableSet.univ_pi ht)]
  have hpre : (permEquiv σ) ⁻¹' (Set.univ.pi t) = Set.univ.pi fun i => t (σ.symm i) := by
    ext ϖ
    simp only [Set.mem_preimage, Set.mem_univ_pi, permEquiv_apply, Function.comp_apply]
    constructor
    · intro h i; simpa using h (σ.symm i)
    · intro h i; simpa using h (σ i)
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => μ (t i))

lemma centerEvent_comp_perm_of {d L : ℕ} (B C₀ R₀ : ℝ) (σ : Equiv.Perm (Fin L))
    {ϖ : Fin L → Pos d × Pos d} (h : CenterEvent B C₀ R₀ ϖ) : CenterEvent B C₀ R₀ (ϖ ∘ σ) := by
  refine ⟨fun i j hij => h.1 (σ i) (σ j) (σ.injective.ne hij), fun i R hBR hRR => ?_⟩
  have hc := h.2 (σ i) R hBR hRR
  have hcard : (Finset.univ.filter (fun l => l ≠ i ∧ ‖((ϖ ∘ σ) l).1 - ((ϖ ∘ σ) i).1‖ ≤ R)).card =
      (Finset.univ.filter (fun l => l ≠ σ i ∧ ‖(ϖ l).1 - (ϖ (σ i)).1‖ ≤ R)).card :=
    Finset.card_equiv σ fun l => by simp
  rw [hcard]; exact hc

lemma centerEvent_comp_perm {d L : ℕ} (B C₀ R₀ : ℝ) (σ : Equiv.Perm (Fin L))
    (ϖ : Fin L → Pos d × Pos d) : CenterEvent B C₀ R₀ (ϖ ∘ σ) ↔ CenterEvent B C₀ R₀ ϖ := by
  refine ⟨fun h => ?_, centerEvent_comp_perm_of B C₀ R₀ σ⟩
  have := centerEvent_comp_perm_of B C₀ R₀ σ.symm h
  simpa [Function.comp_def] using this

/-- **Exchangeability** of the frozen parameter law. -/
lemma paramLaw_map_permEquiv {d : ℕ} (L : ℕ) (cη pη : Pos d → ℝ) (B C₀ R₀ : ℝ)
    (σ : Equiv.Perm (Fin L)) :
    (paramLaw L cη pη B C₀ R₀).map (permEquiv σ) = paramLaw L cη pη B C₀ R₀ := by
  have : SigmaFinite (densLaw cη) := by unfold densLaw; infer_instance
  have : SigmaFinite (densLaw pη) := by unfold densLaw; infer_instance
  have hE : (permEquiv σ) ⁻¹' {ϖ : Fin L → Pos d × Pos d | CenterEvent B C₀ R₀ ϖ} =
      {ϖ | CenterEvent B C₀ R₀ ϖ} := by
    ext ϖ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, permEquiv_apply, centerEvent_comp_perm]
  have hP := pi_map_permEquiv ((densLaw cη).prod (densLaw pη)) σ
  simp only [paramLaw, ProbabilityTheory.cond]
  rw [Measure.map_smul]
  congr 1
  calc ((Measure.pi fun _ : Fin L => (densLaw cη).prod (densLaw pη)).restrict
        {ϖ | CenterEvent B C₀ R₀ ϖ}).map (permEquiv σ)
      = ((Measure.pi fun _ : Fin L => (densLaw cη).prod (densLaw pη)).restrict
        ((permEquiv σ) ⁻¹' {ϖ | CenterEvent B C₀ R₀ ϖ})).map (permEquiv σ) := by rw [hE]
    _ = ((Measure.pi fun _ : Fin L => (densLaw cη).prod (densLaw pη)).map (permEquiv σ)).restrict
        {ϖ | CenterEvent B C₀ R₀ ϖ} := ((permEquiv σ).measurableEmbedding.restrict_map _ _).symm
    _ = _ := by rw [hP]
  exact (permEquiv (X := Pos d × Pos d) σ).measurable.aemeasurable

/-- Extending an injection `Fin k → Fin L` to a permutation agreeing with it on the first `k`
labels. -/
lemma exists_perm_castLE {k L : ℕ} (hk : k ≤ L) (a : Fin k → Fin L) (ha : Function.Injective a) :
    ∃ σ : Equiv.Perm (Fin L), ∀ i, σ (Fin.castLE hk i) = a i := by
  classical
  let e₁ := Equiv.ofInjective (Fin.castLE hk) (Fin.castLE_injective hk)
  let e₂ := Equiv.ofInjective a ha
  let e : {x // x ∈ Set.range (Fin.castLE hk)} ≃ {x // x ∈ Set.range a} := e₁.symm.trans e₂
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ ⟨i, rfl⟩]
  have : e₁.symm ⟨Fin.castLE hk i, ⟨i, rfl⟩⟩ = i := by
    apply e₁.injective; simp [e₁]
  simp only [e, Equiv.trans_apply]
  rw [show (⟨Fin.castLE hk i, ⟨i, rfl⟩⟩ : {x // x ∈ Set.range (Fin.castLE hk)}) =
    ⟨Fin.castLE hk i, ⟨i, rfl⟩⟩ from rfl, this]
  simp [e₂]

/-- Distinct-index marginals of the parameter law equal its first-`k` marginal. -/
lemma paramLaw_map_injective {d : ℕ} (L : ℕ) (cη pη : Pos d → ℝ) (B C₀ R₀ : ℝ) {k : ℕ}
    (hk : k ≤ L) (a : Fin k → Fin L) (ha : Function.Injective a) :
    (paramLaw L cη pη B C₀ R₀).map (fun ϖ (i : Fin k) => ϖ (a i)) =
      (paramLaw L cη pη B C₀ R₀).map (fun ϖ (i : Fin k) => ϖ (Fin.castLE hk i)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_castLE hk a ha
  have hcomp : (fun ϖ : Fin L → Pos d × Pos d => fun i : Fin k => ϖ (a i)) =
      (fun ϖ : Fin L → Pos d × Pos d => fun i : Fin k => ϖ (Fin.castLE hk i)) ∘ permEquiv σ := by
    funext ϖ i; simp [permEquiv_apply, hσ]
  rw [hcomp, ← Measure.map_map (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    (permEquiv σ).measurable, paramLaw_map_permEquiv]

/-- The deletion bound (B's `paramLaw_map_firstK_le` conclusion at a fixed admissible `C₀`)
transfers to every injective choice of `k` indices. -/
lemma paramLaw_map_injective_le {d : ℕ} (c p : Pos d → ℝ) (D R₀ C₀ : ℝ)
    (hdel : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ L in Filter.atTop, ∀ hk : k ≤ L,
      (KineticRiesz.LaneH.paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀).map
          (fun ϖ (i : Fin k) => ϖ (Fin.castLE hk i)) ≤
        ENNReal.ofReal (1 + ε) • Measure.pi (fun _ : Fin k =>
          (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p)))
    (k : ℕ) : ∀ ε > 0, ∀ᶠ L in Filter.atTop, ∀ a : Fin k → Fin L, Function.Injective a →
      (paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀).map (fun ϖ m => ϖ (a m)) ≤
        ENNReal.ofReal (1 + ε) • Measure.pi (fun _ : Fin k => (densLaw c).prod (densLaw p)) := by
  intro ε hε
  filter_upwards [hdel k ε hε] with L hL a ha
  have hk : k ≤ L := by simpa using Fintype.card_le_of_injective a ha
  rw [paramLaw_map_injective L c p _ C₀ R₀ hk a ha]
  exact hL hk

lemma isProbabilityMeasure_densLaw' {d : ℕ} {c : Pos d → ℝ} (hc : IsProbDens c) :
    IsProbabilityMeasure (densLaw c) := by
  constructor
  rw [densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hc.2.1 (Eventually.of_forall hc.1), hc.2.2,
    ENNReal.ofReal_one]

/-- The frozen parameter law is a probability measure or zero. -/
lemma paramLaw_prob_or_zero {d : ℕ} (L : ℕ) {cη pη : Pos d → ℝ} (hc : IsProbDens cη)
    (hp : IsProbDens pη) (B C₀ R₀ : ℝ) :
    IsProbabilityMeasure (paramLaw L cη pη B C₀ R₀) ∨ paramLaw L cη pη B C₀ R₀ = 0 := by
  have := isProbabilityMeasure_densLaw' hc
  have := isProbabilityMeasure_densLaw' hp
  by_cases h0 : (Measure.pi fun _ : Fin L => (densLaw cη).prod (densLaw pη))
      {ϖ | CenterEvent B C₀ R₀ ϖ} = 0
  · right
    simp only [paramLaw, ProbabilityTheory.cond]
    rw [Measure.restrict_eq_zero.2 h0, smul_zero]
  · left; exact ProbabilityTheory.cond_isProbabilityMeasure h0

end Param

/-! ### Truncation of the Riesz potential -/

section Trunc

open KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneG

variable {d : ℕ}

lemma rieszPotential_eq {s : ℝ} (hs : 0 < s) (z : Pos d) :
    rieszPotential s z = ‖z‖ ^ (-s) / s := by
  simp only [rieszPotential, hs.ne', ↓reduceIte]

lemma rieszPotential_nonneg {s : ℝ} (hs : 0 < s) (z : Pos d) : 0 ≤ rieszPotential s z := by
  rw [rieszPotential_eq hs]; positivity

lemma measurable_rieszPotential {s : ℝ} (hs : 0 < s) :
    Measurable (fun z : Pos d => rieszPotential s z) := by
  simp only [rieszPotential_eq hs]
  exact (measurable_norm.pow_const _).div_const _

lemma rieszPotential_zero {s : ℝ} (hs : 0 < s) : rieszPotential s (0 : Pos d) = 0 := by
  rw [rieszPotential_eq hs, norm_zero, Real.zero_rpow (by linarith), zero_div]

lemma rieszPotential_le_of_lt {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) {z : Pos d}
    (hz : ε < ‖z‖) : rieszPotential s z ≤ ε ^ (-s) / s := by
  rw [rieszPotential_eq hs]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hε hz.le (by linarith)) hs.le

/-- Far part `g_s 1_{|z| > ε}` (bounded). -/
noncomputable def farPart (s ε : ℝ) (z : Pos d) : ℝ := if ε < ‖z‖ then rieszPotential s z else 0

/-- Near part `g_s 1_{|z| ≤ ε}`. -/
noncomputable def nearPart (s ε : ℝ) (z : Pos d) : ℝ := if ‖z‖ ≤ ε then rieszPotential s z else 0

lemma far_add_near (s ε : ℝ) (z : Pos d) :
    farPart s ε z + nearPart s ε z = rieszPotential s z := by
  unfold farPart nearPart
  by_cases h : ‖z‖ ≤ ε
  · simp [h, not_lt.2 h]
  · simp [h, lt_of_not_ge h]

lemma measurable_farPart {s : ℝ} (hs : 0 < s) (ε : ℝ) : Measurable (farPart (d := d) s ε) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (measurable_rieszPotential hs) measurable_const

lemma measurable_nearPart {s : ℝ} (hs : 0 < s) (ε : ℝ) : Measurable (nearPart (d := d) s ε) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (measurable_rieszPotential hs) measurable_const

lemma nearPart_nonneg {s : ℝ} (hs : 0 < s) (ε : ℝ) (z : Pos d) : 0 ≤ nearPart s ε z := by
  unfold nearPart; split_ifs
  · exact rieszPotential_nonneg hs z
  · exact le_rfl

lemma abs_farPart_le {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) (z : Pos d) :
    |farPart s ε z| ≤ ε ^ (-s) / s := by
  unfold farPart; split_ifs with h
  · rw [abs_of_nonneg (rieszPotential_nonneg hs z)]; exact rieszPotential_le_of_lt hs hε h
  · simp only [abs_zero]; positivity

/-- The near part has small Lebesgue integral for small `ε` (`0 < s < d`). -/
lemma exists_lintegral_nearPart_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ε > 0, ∫⁻ z : Pos d, ENNReal.ofReal (nearPart s ε z) ≤ δ := by
  have hfin : Module.finrank ℝ (Pos d) = d := finrank_euclideanSpace_fin
  have hint : IntegrableOn (fun z : Pos d => rieszPotential s z) (Metric.ball 0 2) volume := by
    refine integrableOn_ball_of_norm_le_rpow (by rw [hfin]; exact hd) (C := 1 / s) (α := s)
      (by rw [hfin]; exact hsd) (ae_of_all _ fun z => ?_)
      (measurable_rieszPotential hs).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_of_nonneg (rieszPotential_nonneg hs z), rieszPotential_eq hs]
    rw [one_div_mul_eq_div]
  set F : ℕ → Pos d → ℝ≥0∞ := fun n z => ENNReal.ofReal (nearPart s (1 / ((n : ℝ) + 1)) z)
  set bound : Pos d → ℝ≥0∞ := (Metric.ball (0 : Pos d) 2).indicator
    fun z => ENNReal.ofReal (rieszPotential s z)
  have hbound_fin : ∫⁻ z, bound z ≠ ∞ := by
    rw [lintegral_indicator measurableSet_ball]
    have := hint.2
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) this)
    refine setLIntegral_congr_fun measurableSet_ball fun z _ => ?_
    rw [Real.enorm_of_nonneg (rieszPotential_nonneg hs z)]
  have hFle : ∀ n, ∀ z, F n z ≤ bound z := by
    intro n z
    simp only [F, bound, nearPart]
    split_ifs with h
    · have hz : z ∈ Metric.ball (0 : Pos d) 2 := by
        rw [mem_ball_zero_iff]
        have : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
        linarith
      rw [Set.indicator_of_mem hz]
    · simp
  have hlim : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0) := by
    intro z
    by_cases hz : z = 0
    · simp [F, nearPart, hz, rieszPotential_zero hs]
    · have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ‖z‖ := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos)
        exact this
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hev] with n hn
      have hn' : ¬ ‖z‖ ≤ ((n : ℝ) + 1)⁻¹ := by rw [← one_div]; exact not_le.2 hn
      simp [F, nearPart, hn']
  have hmeas : ∀ n, Measurable (F n) := fun n =>
    ENNReal.measurable_ofReal.comp (measurable_nearPart hs _)
  have htend := tendsto_lintegral_of_dominated_convergence bound hmeas
    (fun n => ae_of_all _ (hFle n)) hbound_fin (ae_of_all _ hlim)
  simp only [lintegral_zero] at htend
  obtain ⟨n, hn⟩ := (htend.eventually (ge_mem_nhds hδ)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

/-- Pair integrals of a difference function against `c ⊗ c` with `c ≤ M`. -/
lemma lintegral_prod_sub_le {c : Pos d → ℝ} (hc : IsProbDens c) {M : ℝ} (hM : ∀ x, c x ≤ M)
    {F : Pos d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F (q.1 - q.2) ∂((densLaw c).prod (densLaw c)) ≤ ENNReal.ofReal M * ∫⁻ z, F z := by
  have := isProbabilityMeasure_densLaw' hc
  have hcm : AEMeasurable (fun x => ENNReal.ofReal (c x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hc.2.1.aemeasurable
  rw [lintegral_prod_symm (fun q : Pos d × Pos d => F (q.1 - q.2))
    (hF.comp measurable_sub).aemeasurable]
  calc ∫⁻ y, ∫⁻ x, F ((x, y).1 - (x, y).2) ∂densLaw c ∂densLaw c
      ≤ ∫⁻ _y : Pos d, ENNReal.ofReal M * (∫⁻ z, F z) ∂densLaw c := by
        refine lintegral_mono fun y => ?_
        simp only [densLaw]
        rw [lintegral_withDensity_eq_lintegral_mul₀ hcm (g := fun x => F (x - y))
          (hF.comp (measurable_id.sub measurable_const)).aemeasurable]
        calc ∫⁻ x, ((fun x => ENNReal.ofReal (c x)) * fun x => F (x - y)) x
            ≤ ∫⁻ x, ENNReal.ofReal M * F (x - y) := lintegral_mono fun x => by
              simp only [Pi.mul_apply]
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM x)) _
          _ = ENNReal.ofReal M * ∫⁻ x, F (x - y) := lintegral_const_mul _
              (hF.comp (measurable_id.sub measurable_const))
          _ = ENNReal.ofReal M * ∫⁻ z, F z := by rw [lintegral_sub_right_eq_self]
    _ = ENNReal.ofReal M * ∫⁻ z, F z := by rw [lintegral_const, measure_univ, mul_one]

end Trunc

/-! ### Assembly of eq:centE -/

section CentE

open KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneG

variable {d : ℕ}

lemma abs_le_amgm {y δ : ℝ} (hδ : 0 < δ) : |y| ≤ δ / 2 + y ^ 2 / (2 * δ) := by
  have h : 2 * δ * |y| ≤ δ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (|y| - δ), sq_abs y]
  have : δ / 2 + y ^ 2 / (2 * δ) = (δ ^ 2 + y ^ 2) / (2 * δ) := by field_simp
  rw [this, le_div_iff₀ (by positivity)]
  linarith

lemma abs_pairAvg_le {β : Type*} {L : ℕ} (hL : 1 ≤ L) {K : β × β → ℝ} {Mk : ℝ}
    (hK : ∀ y, |K y| ≤ Mk) (ϖ : Fin L → β) :
    |((L : ℝ) ^ 2)⁻¹ * ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag, K (ϖ q.1, ϖ q.2)| ≤ Mk := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hMk : 0 ≤ Mk := le_trans (abs_nonneg _) (hK (ϖ ⟨0, hL⟩, ϖ ⟨0, hL⟩))
  have hcard : (((Finset.univ : Finset (Fin L)).offDiag.card : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have : L * L - L ≤ L * L := Nat.sub_le _ _
    calc ((L * L - L : ℕ) : ℝ) ≤ ((L * L : ℕ) : ℝ) := by exact_mod_cast this
      _ = (L : ℝ) ^ 2 := by push_cast; ring
  rw [abs_mul, abs_of_pos (by positivity)]
  calc ((L : ℝ) ^ 2)⁻¹ * |∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag, K (ϖ q.1, ϖ q.2)|
      ≤ ((L : ℝ) ^ 2)⁻¹ * ((Finset.univ : Finset (Fin L)).offDiag.card * Mk) := by
        gcongr
        calc _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag, |K (ϖ q.1, ϖ q.2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q ∈ (Finset.univ : Finset (Fin L)).offDiag, Mk := Finset.sum_le_sum fun q _ => hK _
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((L : ℝ) ^ 2)⁻¹ * ((L : ℝ) ^ 2 * Mk) := by gcongr
    _ = Mk := by field_simp

/-- The centre marginal of `(c ⊗ p) ⊗ (c ⊗ p)`. -/
lemma map_centers_prod {c p : Pos d → ℝ} (hc : IsProbDens c) (hp : IsProbDens p) :
    (((densLaw c).prod (densLaw p)).prod ((densLaw c).prod (densLaw p))).map
      (fun r => (r.1.1, r.2.1)) = (densLaw c).prod (densLaw c) := by
  have := isProbabilityMeasure_densLaw' hc
  have := isProbabilityMeasure_densLaw' hp
  have : SigmaFinite (densLaw c) := by unfold densLaw; infer_instance
  have : SigmaFinite (densLaw p) := by unfold densLaw; infer_instance
  have h := Measure.map_prod_map ((densLaw c).prod (densLaw p)) ((densLaw c).prod (densLaw p))
    measurable_fst measurable_fst
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h
  rw [h]; rfl

/-- **Two-point truncation bound**: under the deletion bound, the expected pair average of a
nonnegative difference function is eventually at most twice its `c ⊗ c` integral. -/
lemma lintegral_pairAvg_le_of_del {c p : Pos d → ℝ} (hc : IsProbDens c) (hp : IsProbDens p)
    (D R₀ C₀ : ℝ)
    (hdel : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ L in Filter.atTop, ∀ hk : k ≤ L,
      (KineticRiesz.LaneH.paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀).map
          (fun ϖ (i : Fin k) => ϖ (Fin.castLE hk i)) ≤
        ENNReal.ofReal (1 + ε) • Measure.pi (fun _ : Fin k =>
          (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p)))
    {F : Pos d → ℝ≥0∞} (hF : Measurable F) :
    ∀ᶠ L : ℕ in atTop, ∫⁻ ϖ, ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag,
        ENNReal.ofReal (((L : ℝ) ^ 2)⁻¹) * F ((ϖ q.1).1 - (ϖ q.2).1)
          ∂(paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀) ≤
      ENNReal.ofReal 2 * ∫⁻ z, F (z.1 - z.2) ∂((densLaw c).prod (densLaw c)) := by
  have := isProbabilityMeasure_densLaw' hc
  have := isProbabilityMeasure_densLaw' hp
  set μ := (densLaw c).prod (densLaw p) with hμ
  set J := ∫⁻ z, F (z.1 - z.2) ∂((densLaw c).prod (densLaw c))
  have h2 := paramLaw_map_injective_le c p D R₀ C₀ hdel 2 1 one_pos
  simp only [show (1 : ℝ) + 1 = 2 by norm_num] at h2
  filter_upwards [h2] with L hL
  set π := paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀
  have hmeasq : ∀ q : Fin L × Fin L,
      Measurable fun ϖ : Fin L → Pos d × Pos d => F ((ϖ q.1).1 - (ϖ q.2).1) := fun q =>
    hF.comp (((measurable_pi_apply q.1).fst).sub ((measurable_pi_apply q.2).fst))
  have hterm : ∀ q ∈ (Finset.univ : Finset (Fin L)).offDiag,
      ∫⁻ ϖ, F ((ϖ q.1).1 - (ϖ q.2).1) ∂π ≤ ENNReal.ofReal 2 * J := by
    intro q hq
    have hq' : q.1 ≠ q.2 := (Finset.mem_offDiag.1 hq).2.2
    set a : Fin 2 → Fin L := ![q.1, q.2]
    have ha : Function.Injective a := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [a, eq_comm]
    have hmeas : Measurable (fun ϖ : Fin L → Pos d × Pos d => fun m => ϖ (a m)) :=
      measurable_pi_iff.2 fun m => measurable_pi_apply (a m)
    set H : (Pos d × Pos d) × (Pos d × Pos d) → ℝ≥0∞ := fun r => F (r.1.1 - r.2.1)
    have hH : Measurable H := hF.comp (measurable_fst.fst.sub measurable_snd.fst)
    set G : (Fin 2 → Pos d × Pos d) → ℝ≥0∞ := fun y => H (y 0, y 1)
    have hG : Measurable G := hH.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
    have e1 : ∫⁻ ϖ, F ((ϖ q.1).1 - (ϖ q.2).1) ∂π = ∫⁻ y, G y ∂(π.map fun ϖ m => ϖ (a m)) := by
      rw [lintegral_map hG hmeas]; rfl
    have e2 : ∫⁻ y, G y ∂(Measure.pi fun _ : Fin 2 => μ) = J := by
      have hpair : Measurable (fun y : Fin 2 → Pos d × Pos d => (y 0, y 1)) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
      have h1 : ∫⁻ y, G y ∂(Measure.pi fun _ : Fin 2 => μ) =
          ∫⁻ r, H r ∂((Measure.pi fun _ : Fin 2 => μ).map fun y => (y 0, y 1)) := by
        rw [lintegral_map hH hpair]
      rw [h1, pi_map_pair μ (by decide : (0 : Fin 2) ≠ 1)]
      have hcm : Measurable (fun r : (Pos d × Pos d) × (Pos d × Pos d) => (r.1.1, r.2.1)) :=
        measurable_fst.fst.prodMk measurable_snd.fst
      have h3 : ∫⁻ z, F (z.1 - z.2) ∂((μ.prod μ).map fun r => (r.1.1, r.2.1)) =
          ∫⁻ r, H r ∂(μ.prod μ) := lintegral_map (hF.comp measurable_sub) hcm
      rw [← h3, hμ, map_centers_prod hc hp]
    rw [e1]
    calc ∫⁻ y, G y ∂(π.map fun ϖ m => ϖ (a m))
        ≤ ∫⁻ y, G y ∂(ENNReal.ofReal 2 • Measure.pi fun _ : Fin 2 => μ) :=
          lintegral_mono' (hL a ha) le_rfl
      _ = ENNReal.ofReal 2 * J := by rw [lintegral_smul_measure, e2]; rfl
  rw [lintegral_finsetSum _ fun q _ => (hmeasq q).const_mul _]
  calc ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag,
        ∫⁻ ϖ, ENNReal.ofReal (((L : ℝ) ^ 2)⁻¹) * F ((ϖ q.1).1 - (ϖ q.2).1) ∂π
      = ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag,
          ENNReal.ofReal (((L : ℝ) ^ 2)⁻¹) * ∫⁻ ϖ, F ((ϖ q.1).1 - (ϖ q.2).1) ∂π :=
        Finset.sum_congr rfl fun q _ => lintegral_const_mul _ (hmeasq q)
    _ ≤ ∑ _q ∈ (Finset.univ : Finset (Fin L)).offDiag,
          ENNReal.ofReal (((L : ℝ) ^ 2)⁻¹) * (ENNReal.ofReal 2 * J) :=
        Finset.sum_le_sum fun q hq => by gcongr; exact hterm q hq
    _ = ((Finset.univ : Finset (Fin L)).offDiag.card : ℝ≥0∞) *
          ENNReal.ofReal (((L : ℝ) ^ 2)⁻¹) * (ENNReal.ofReal 2 * J) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ 1 * (ENNReal.ofReal 2 * J) := by
        gcongr
        rcases Nat.eq_zero_or_pos L with hL0 | hL0
        · subst hL0; simp
        · have hLpos : (0 : ℝ) < L := by exact_mod_cast hL0
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
          have : ((L * L - L : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 := by
            calc ((L * L - L : ℕ) : ℝ) ≤ ((L * L : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
              _ = (L : ℝ) ^ 2 := by push_cast; ring
          calc ((L * L - L : ℕ) : ℝ) * ((L : ℝ) ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ 2)⁻¹ := by
                gcongr
            _ = 1 := by field_simp
    _ = ENNReal.ofReal 2 * J := one_mul _

/-- eq:centE, conditional on the deletion bound at a fixed `C₀` (internal; the headline helper
`centE` below discharges `hdel` with B's `paramLaw_map_firstK_le`). -/
theorem centE_of_del (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) {c p : Pos d → ℝ}
    (hc : IsProbDens c) (hp : IsProbDens p) {M : ℝ} (hM : ∀ x, c x ≤ M) (D R₀ C₀ : ℝ)
    (hdel : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ L in Filter.atTop, ∀ hk : k ≤ L,
      (KineticRiesz.LaneH.paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀).map
          (fun ϖ (i : Fin k) => ϖ (Fin.castLE hk i)) ≤
        ENNReal.ofReal (1 + ε) • Measure.pi (fun _ : Fin k =>
          (KineticRiesz.LaneG.densLaw c).prod (KineticRiesz.LaneG.densLaw p))) :
    Tendsto (fun L : ℕ => ∫⁻ ϖ, ‖((L : ℝ) ^ 2)⁻¹ *
        ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag, rieszPotential s ((ϖ q.1).1 - (ϖ q.2).1) -
          ∫ z, rieszPotential s (z.1 - z.2) ∂((densLaw c).prod (densLaw c))‖ₑ
        ∂(paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀)) atTop (𝓝 0) := by
  have := isProbabilityMeasure_densLaw' hc
  have := isProbabilityMeasure_densLaw' hp
  set ν := (densLaw c).prod (densLaw c) with hν
  set μ := (densLaw c).prod (densLaw p) with hμ
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδt : δ = ∞
  · exact Eventually.of_forall fun _ => hδt ▸ le_top
  set η := δ.toReal with hηdef
  have hη : 0 < η := ENNReal.toReal_pos hδ.ne' hδt
  have hηδ : ENNReal.ofReal η = δ := ENNReal.ofReal_toReal hδt
  set M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  obtain ⟨ε, hε, hnear⟩ := exists_lintegral_nearPart_le hd hs hsd
    (δ := ENNReal.ofReal (η / (8 * (M' + 1)))) (ENNReal.ofReal_pos.2 (by positivity))
  have hnm : Measurable (fun z : Pos d => ENNReal.ofReal (nearPart s ε z)) :=
    ENNReal.measurable_ofReal.comp (measurable_nearPart hs ε)
  set Jl := ∫⁻ z, ENNReal.ofReal (nearPart s ε (z.1 - z.2)) ∂ν with hJl
  have hJle : Jl ≤ ENNReal.ofReal (η / 8) := by
    calc Jl ≤ ENNReal.ofReal M * ∫⁻ z, ENNReal.ofReal (nearPart s ε z) :=
          lintegral_prod_sub_le hc hM hnm
      _ ≤ ENNReal.ofReal M' * ENNReal.ofReal (η / (8 * (M' + 1))) := by
          gcongr; exact le_max_left _ _
      _ = ENNReal.ofReal (M' * (η / (8 * (M' + 1)))) := (ENNReal.ofReal_mul hM').symm
      _ ≤ ENNReal.ofReal (η / 8) := by
          apply ENNReal.ofReal_le_ofReal
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hJfin : Jl ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJle
  have hnint : Integrable (fun z : Pos d × Pos d => nearPart s ε (z.1 - z.2)) ν := by
    refine ⟨((measurable_nearPart hs ε).comp measurable_sub).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : (fun z : Pos d × Pos d => ‖nearPart s ε (z.1 - z.2)‖ₑ) =
        fun z => ENNReal.ofReal (nearPart s ε (z.1 - z.2)) := by
      funext z; exact Real.enorm_of_nonneg (nearPart_nonneg hs ε _)
    rw [this]; exact lt_top_iff_ne_top.2 hJfin
  set Mk := ε ^ (-s) / s
  have hMk : 0 ≤ Mk := by positivity
  have hfint : Integrable (fun z : Pos d × Pos d => farPart s ε (z.1 - z.2)) ν :=
    Integrable.of_bound ((measurable_farPart hs ε).comp measurable_sub).aestronglyMeasurable Mk
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_farPart_le hs hε _)
  set Ifar := ∫ z, farPart s ε (z.1 - z.2) ∂ν with hIfar
  set Jr := ∫ z, nearPart s ε (z.1 - z.2) ∂ν with hJrdef
  have hI : ∫ z, rieszPotential s (z.1 - z.2) ∂ν = Ifar + Jr := by
    rw [hIfar, hJrdef, ← integral_add hfint hnint]
    congr 1; funext z; exact (far_add_near s ε _).symm
  have hJr : ENNReal.ofReal Jr = Jl := by
    rw [hJrdef, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => nearPart_nonneg hs ε _)
      ((measurable_nearPart hs ε).comp measurable_sub).aestronglyMeasurable,
      ENNReal.ofReal_toReal hJfin]
  have hJr0 : 0 ≤ Jr := integral_nonneg fun z => nearPart_nonneg hs ε _
  have hIfarb : |Ifar| ≤ Mk := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (C := Mk)
      (f := fun z : Pos d × Pos d => farPart s ε (z.1 - z.2))
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_farPart_le hs hε _)
    simpa [Real.norm_eq_abs] using this
  set K : (Pos d × Pos d) × (Pos d × Pos d) → ℝ := fun r => farPart s ε (r.1.1 - r.2.1) with hK
  have hKm : Measurable K :=
    (measurable_farPart hs ε).comp (measurable_fst.fst.sub measurable_snd.fst)
  have hKb : ∀ r, |K r| ≤ Mk := fun r => abs_farPart_le hs hε _
  have hKI : ∫ r, K r ∂(μ.prod μ) = Ifar := by
    have hcm : Measurable (fun r : (Pos d × Pos d) × (Pos d × Pos d) => (r.1.1, r.2.1)) :=
      measurable_fst.fst.prodMk measurable_snd.fst
    have h1 : Ifar = ∫ z, farPart s ε (z.1 - z.2) ∂((μ.prod μ).map fun r => (r.1.1, r.2.1)) := by
      rw [hμ, map_centers_prod hc hp]
    rw [h1, integral_map hcm.aemeasurable (f := fun z : Pos d × Pos d => farPart s ε (z.1 - z.2))
      ((measurable_farPart hs ε).comp measurable_sub).aestronglyMeasurable]
  have hcore := tendsto_integral_sq_pairAvg μ (fun L => paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀)
    (fun L => paramLaw_prob_or_zero L hc hp _ C₀ R₀)
    (paramLaw_map_injective_le c p D R₀ C₀ hdel 4) hKm hKb
  rw [hKI] at hcore
  set δ0 := η / 4 with hδ0def
  have hδ0 : 0 < δ0 := by positivity
  have hY := hcore.eventually (gt_mem_nhds (show (0 : ℝ) < η ^ 2 / 16 by positivity))
  have hN := lintegral_pairAvg_le_of_del hc hp D R₀ C₀ hdel hnm
  filter_upwards [hY, hN, eventually_ge_atTop 1] with L hYL hNL hL1
  rcases paramLaw_prob_or_zero L hc hp ((L : ℝ) ^ (-D)) C₀ R₀ with hpr | hz
  swap
  · rw [hz, lintegral_zero_measure]; exact bot_le
  set π := paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀
  set S := (Finset.univ : Finset (Fin L)).offDiag
  set U : (Fin L → Pos d × Pos d) → ℝ := fun ϖ =>
    ((L : ℝ) ^ 2)⁻¹ * ∑ q ∈ S, K (ϖ q.1, ϖ q.2) with hU
  set T : (Fin L → Pos d × Pos d) → ℝ := fun ϖ =>
    ((L : ℝ) ^ 2)⁻¹ * ∑ q ∈ S, nearPart s ε ((ϖ q.1).1 - (ϖ q.2).1) with hT
  have hT0 : ∀ ϖ, 0 ≤ T ϖ := fun ϖ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => nearPart_nonneg hs ε _)
  have hsplit : ∀ ϖ : Fin L → Pos d × Pos d,
      ((L : ℝ) ^ 2)⁻¹ * ∑ q ∈ S, rieszPotential s ((ϖ q.1).1 - (ϖ q.2).1) - (Ifar + Jr) =
        (U ϖ - Ifar) + T ϖ - Jr := by
    intro ϖ
    have hsum : ∑ q ∈ S, rieszPotential s ((ϖ q.1).1 - (ϖ q.2).1) =
        ∑ q ∈ S, K (ϖ q.1, ϖ q.2) + ∑ q ∈ S, nearPart s ε ((ϖ q.1).1 - (ϖ q.2).1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => (far_add_near s ε _).symm
    simp only [hU, hT]; rw [hsum]; ring
  have hUm : Measurable U := (Finset.measurable_sum _ fun q _ =>
    hKm.comp ((measurable_pi_apply q.1).prodMk (measurable_pi_apply q.2))).const_mul _
  have hTm : Measurable T := (Finset.measurable_sum _ fun q _ =>
    (measurable_nearPart hs ε).comp
      (((measurable_pi_apply q.1).fst).sub ((measurable_pi_apply q.2).fst))).const_mul _
  set A : (Fin L → Pos d × Pos d) → ℝ := fun ϖ => δ0 / 2 + (U ϖ - Ifar) ^ 2 / (2 * δ0) with hA
  have hAm : Measurable A :=
    measurable_const.add (((hUm.sub_const _).pow_const 2).div_const _)
  have hpt : ∀ ϖ, ‖((L : ℝ) ^ 2)⁻¹ * ∑ q ∈ S, rieszPotential s ((ϖ q.1).1 - (ϖ q.2).1) -
      ∫ z, rieszPotential s (z.1 - z.2) ∂ν‖ₑ ≤
        ENNReal.ofReal (A ϖ) + ENNReal.ofReal (T ϖ) + ENNReal.ofReal Jr := by
    intro ϖ
    rw [hI, hsplit]
    calc ‖(U ϖ - Ifar) + T ϖ - Jr‖ₑ ≤ ‖(U ϖ - Ifar) + T ϖ‖ₑ + ‖Jr‖ₑ := enorm_sub_le
      _ ≤ ‖U ϖ - Ifar‖ₑ + ‖T ϖ‖ₑ + ‖Jr‖ₑ := by gcongr; exact enorm_add_le _ _
      _ ≤ ENNReal.ofReal (A ϖ) + ENNReal.ofReal (T ϖ) + ENNReal.ofReal Jr := by
          rw [Real.enorm_eq_ofReal_abs, Real.enorm_of_nonneg (hT0 ϖ), Real.enorm_of_nonneg hJr0]
          gcongr
          exact abs_le_amgm hδ0
  -- the three integrals
  have hYb : ∀ ϖ, |U ϖ - Ifar| ≤ 2 * Mk := fun ϖ => by
    have := abs_pairAvg_le hL1 hKb ϖ
    calc |U ϖ - Ifar| ≤ |U ϖ| + |Ifar| := abs_sub _ _
      _ ≤ 2 * Mk := by linarith
  have hY2int : Integrable (fun ϖ => (U ϖ - Ifar) ^ 2) π :=
    Integrable.of_bound ((hUm.sub_const _).pow_const 2).aestronglyMeasurable ((2 * Mk) ^ 2)
      (ae_of_all _ fun ϖ => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hYb ϖ) 2)
  have hAint : Integrable A π := (integrable_const _).add (hY2int.div_const _)
  have hA0 : ∀ ϖ, 0 ≤ A ϖ := fun ϖ => by simp only [hA]; positivity
  have hIA : ∫⁻ ϖ, ENNReal.ofReal (A ϖ) ∂π ≤ ENNReal.ofReal (η / 4) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hAint (ae_of_all _ hA0)]
    apply ENNReal.ofReal_le_ofReal
    simp only [hA]
    rw [integral_add (integrable_const _) (hY2int.div_const _), integral_const, probReal_univ,
      one_smul, integral_div]
    have hYL' : ∫ ϖ, (U ϖ - Ifar) ^ 2 ∂π < η ^ 2 / 16 := hYL
    rw [hδ0def]
    have h2 : (∫ ϖ, (U ϖ - Ifar) ^ 2 ∂π) / (2 * (η / 4)) ≤ η / 8 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hIT : ∫⁻ ϖ, ENNReal.ofReal (T ϖ) ∂π ≤ ENNReal.ofReal (η / 4) := by
    have hrw : ∀ ϖ, ENNReal.ofReal (T ϖ) = ∑ q ∈ S,
        ENNReal.ofReal (((L : ℝ) ^ 2)⁻¹) * ENNReal.ofReal (nearPart s ε ((ϖ q.1).1 - (ϖ q.2).1)) := by
      intro ϖ
      simp only [hT]
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun q _ => nearPart_nonneg hs ε _), Finset.mul_sum]
    simp_rw [hrw]
    calc _ ≤ ENNReal.ofReal 2 * Jl := hNL
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (η / 8) := by gcongr
      _ = ENNReal.ofReal (η / 4) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  calc ∫⁻ ϖ, ‖((L : ℝ) ^ 2)⁻¹ * ∑ q ∈ S, rieszPotential s ((ϖ q.1).1 - (ϖ q.2).1) -
        ∫ z, rieszPotential s (z.1 - z.2) ∂ν‖ₑ ∂π
      ≤ ∫⁻ ϖ, (ENNReal.ofReal (A ϖ) + ENNReal.ofReal (T ϖ) + ENNReal.ofReal Jr) ∂π :=
        lintegral_mono hpt
    _ = ∫⁻ ϖ, ENNReal.ofReal (A ϖ) ∂π + ∫⁻ ϖ, ENNReal.ofReal (T ϖ) ∂π + ENNReal.ofReal Jr := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left hAm.ennreal_ofReal,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 8) := by
        rw [hJr]; gcongr
    _ ≤ δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← hηδ]
        apply ENNReal.ofReal_le_ofReal; linarith

/-- **eq:centE** (l.7696-7700): for `0 < s < d`, densities `c, p` with `c ≤ M`, and `1/d < D`, there is
`C₀₀` such that for every `C₀ ≥ C₀₀` the ordered-pair average `L⁻² ∑_{i ≠ j} g_s(c_i - c_j)` converges to
`∬ g_s(x - y) c(x) c(y)` in `L¹(π_L)`. The deletion input is B's `paramLaw_map_firstK_le`. -/
theorem centE {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) (c p : Pos d → ℝ)
    (hc : IsProbDens c) (hp : IsProbDens p) {M : ℝ} (hM : ∀ x, c x ≤ M) (D : ℝ)
    (hD : 1 / (d : ℝ) < D) (R₀ : ℝ) :
    ∃ C₀₀ : ℝ, ∀ C₀ ≥ C₀₀, Tendsto (fun L : ℕ => ∫⁻ ϖ, ‖((L : ℝ) ^ 2)⁻¹ *
        ∑ q ∈ (Finset.univ : Finset (Fin L)).offDiag, rieszPotential s ((ϖ q.1).1 - (ϖ q.2).1) -
          ∫ z, rieszPotential s (z.1 - z.2) ∂((densLaw c).prod (densLaw c))‖ₑ
        ∂(paramLaw L c p ((L : ℝ) ^ (-D)) C₀ R₀)) atTop (𝓝 0) := by
  obtain ⟨C₀₀, hdel⟩ := KineticRiesz.Impl.Deletion.paramLaw_map_firstK_le hd c p hc hp hM D hD R₀
  exact ⟨C₀₀, fun C₀ hC₀ => centE_of_del hd hs hsd hc hp hM D R₀ C₀ (hdel C₀ hC₀)⟩

end CentE

end KineticRiesz.Impl.LaneH.CentE
