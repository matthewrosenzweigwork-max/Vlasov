module

public import KineticRiesz.Impl.LaneH.KLConv
public import KineticRiesz.LaneG.FailureLaw
public import KineticRiesz.Frozen.Shared.margLE

/-!
# th:failure (iv), node Fiv5a: fixed marginals as a mixture over label patterns

Source: sec:jointentropy l.6474-6497 and sec:logpair l.6499-6503.  The fixed marginal
`Q°_{N,k}` of the permuted law is the uniform average over label permutations of the marginals
of the unpermuted law; "by convexity over the choices of labels" it splits into the part `ν_{N,k}`
where the `k` sampled labels come from different groups (bounded by eq:dom) and the exceptional
part, whose weight is `O_k(1/N)` (one complete pair) or `O_k(1/N²)` (two complete pairs), and
which is bounded label choice by label choice.

Proved here (generic, any measurable space / any law `μ`):
* `isProbabilityMeasure_sum_smul`, `klDiv_sum_smul_le`: finite convexity of `klDiv` in its
  first argument (from Lane H's staged two-point `klDiv_mix_le`, provenance H, EXT-klconv);
* `klDiv_avg_le`: uniform averages;
* `klDiv_avg_split_le`: split of a uniform average along a predicate: the good part keeps its
  averaged law, the bad part is bounded choice by choice;
* `margLE_symmLaw`: `margLE k (symmLaw μ)` is the uniform average over `σ` of the laws of the
  labels `σ (castLE i)`;
* `klDiv_margLE_symmLaw_le`: the assembled label-pattern bound for any predicate on `σ`.

UNCONDITIONAL. Proof-internal helpers for th:failure (Fiv5/Fiv6); no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory InformationTheory KineticRiesz KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal

section Mix

variable {α : Type*} [MeasurableSpace α]

theorem isProbabilityMeasure_sum_smul {ι : Type*} (S : Finset ι) (w : ι → ℝ≥0)
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (hw : ∑ i ∈ S, w i = 1) :
    IsProbabilityMeasure (∑ i ∈ S, w i • μ i) := by
  constructor
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.ofNNReal_finsetSum, hw, ENNReal.coe_one]

/-- Finite convexity of `klDiv` in its first argument. -/
theorem klDiv_sum_smul_le {ι : Type*} [DecidableEq ι] (ν : Measure α) [IsProbabilityMeasure ν]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι) :
    ∀ w : ι → ℝ≥0, ∑ i ∈ S, w i = 1 →
      klDiv (∑ i ∈ S, w i • μ i) ν ≤ ∑ i ∈ S, (w i : ℝ≥0∞) * klDiv (μ i) ν := by
  induction S using Finset.induction_on with
  | empty => intro w hw; simp at hw
  | insert a S ha ih =>
    intro w hw
    rw [Finset.sum_insert ha] at hw
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    set W := ∑ i ∈ S, w i with hW
    by_cases hW0 : W = 0
    · have hzero : ∀ i ∈ S, w i = 0 := Finset.sum_eq_zero_iff.1 hW0
      have hwa : w a = 1 := by rw [hW0, add_zero] at hw; exact hw
      have h1 : ∑ i ∈ S, w i • μ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
      have h2 : ∑ i ∈ S, (w i : ℝ≥0∞) * klDiv (μ i) ν = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi]; simp
      rw [h1, h2, hwa, one_smul, add_zero, add_zero, ENNReal.coe_one, one_mul]
    · set w' : ι → ℝ≥0 := fun i => w i / W with hw'_def
      have hw' : ∑ i ∈ S, w' i = 1 := by
        simp only [hw'_def, ← Finset.sum_div]
        exact div_self hW0
      have := isProbabilityMeasure_sum_smul S w' μ hw'
      have hWw : ∀ i, W * w' i = w i := fun i => by
        simp only [hw'_def]
        exact mul_div_cancel₀ (w i) hW0
      have hsplit : ∑ i ∈ S, w i • μ i = W • ∑ i ∈ S, w' i • μ i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, hWw]
      have hta : w a ≤ 1 := by rw [← hw]; exact le_self_add
      have h1t : 1 - w a = W := by rw [← hw]; exact add_tsub_cancel_left _ _
      have hmix := KineticRiesz.Impl.LaneH.klDiv_mix_le (μ₁ := μ a)
        (μ₂ := ∑ i ∈ S, w' i • μ i) (ν := ν) (w a) hta
      rw [h1t] at hmix
      rw [hsplit]
      refine hmix.trans (add_le_add_right ?_ _)
      calc (W : ℝ≥0∞) * klDiv (∑ i ∈ S, w' i • μ i) ν
          ≤ W * ∑ i ∈ S, (w' i : ℝ≥0∞) * klDiv (μ i) ν := by gcongr; exact ih w' hw'
        _ = ∑ i ∈ S, (w i : ℝ≥0∞) * klDiv (μ i) ν := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, ← ENNReal.coe_mul, hWw]

theorem inv_card_smul_sum {ι : Type*} (μ : ι → Measure α) (S : Finset ι) :
    (S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, μ i = ∑ i ∈ S, ((S.card : ℝ≥0)⁻¹ : ℝ≥0) • μ i := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hc : (S.card : ℝ≥0) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.smul_def, ENNReal.coe_inv hc, ENNReal.coe_natCast]

/-- Convexity over a uniform average. -/
theorem klDiv_avg_le {ι : Type*} [DecidableEq ι] (ν : Measure α) [IsProbabilityMeasure ν]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι) (hS : S.Nonempty) :
    klDiv ((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, μ i) ν ≤
      (S.card : ℝ≥0∞)⁻¹ * ∑ i ∈ S, klDiv (μ i) ν := by
  have hc : (S.card : ℝ≥0) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hw : ∑ _i ∈ S, ((S.card : ℝ≥0)⁻¹ : ℝ≥0) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]
  rw [inv_card_smul_sum]
  refine (klDiv_sum_smul_le ν μ S _ hw).trans_eq ?_
  rw [Finset.mul_sum, ENNReal.coe_inv hc, ENNReal.coe_natCast]

theorem isProbabilityMeasure_avg {ι : Type*} (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι) (hS : S.Nonempty) :
    IsProbabilityMeasure ((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, μ i) := by
  have hc : (S.card : ℝ≥0) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [inv_card_smul_sum]
  refine isProbabilityMeasure_sum_smul S _ μ ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- Split of a uniform average along a predicate `p`: the good part (`p`) keeps its averaged
law; the bad part is bounded choice by choice. -/
theorem klDiv_avg_split_le {ι : Type*} [DecidableEq ι] (ν : Measure α) [IsProbabilityMeasure ν]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι) (hS : S.Nonempty)
    (p : ι → Prop) [DecidablePred p] :
    klDiv ((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, μ i) ν ≤
      ((S.filter p).card / S.card : ℝ≥0∞) *
          klDiv (((S.filter p).card : ℝ≥0∞)⁻¹ • ∑ i ∈ S.filter p, μ i) ν +
        (S.card : ℝ≥0∞)⁻¹ * ∑ i ∈ S.filter (fun i => ¬ p i), klDiv (μ i) ν := by
  set G := S.filter p with hG
  set B := S.filter (fun i => ¬ p i) with hB
  have hcard : G.card + B.card = S.card := Finset.card_filter_add_card_filter_not p
  have hSc : (S.card : ℝ≥0) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rcases G.eq_empty_or_nonempty with hG0 | hGn
  · -- all choices are bad
    have hBS : B = S := by
      rw [hB]; refine Finset.filter_true_of_mem fun i hi hpi => ?_
      have : i ∈ G := Finset.mem_filter.2 ⟨hi, hpi⟩
      rw [hG0] at this; simp at this
    rw [hG0, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, zero_mul, zero_add]
    have := klDiv_avg_le ν μ S hS
    rw [← hBS] at this ⊢
    exact this
  rcases B.eq_empty_or_nonempty with hB0 | hBn
  · -- all choices are good
    have hGS : G = S := by
      rw [hG]; refine Finset.filter_true_of_mem fun i hi => ?_
      by_contra hpi
      have : i ∈ B := Finset.mem_filter.2 ⟨hi, hpi⟩
      rw [hB0] at this; simp at this
    rw [hB0, Finset.sum_empty, mul_zero, add_zero, hGS,
      ENNReal.div_self (by exact_mod_cast hS.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]
  -- both parts nonempty: two-point mixture
  have := isProbabilityMeasure_avg μ G hGn
  have := isProbabilityMeasure_avg μ B hBn
  have hGc : (G.card : ℝ≥0) ≠ 0 := by exact_mod_cast hGn.card_pos.ne'
  have hBc : (B.card : ℝ≥0) ≠ 0 := by exact_mod_cast hBn.card_pos.ne'
  set t : ℝ≥0 := (G.card : ℝ≥0) / S.card with ht
  have hcardR : (G.card : ℝ≥0) + B.card = S.card := by exact_mod_cast hcard
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one₀ (by exact_mod_cast hS.card_pos)]
    rw [← hcardR]; exact le_self_add
  have h1t : 1 - t = (B.card : ℝ≥0) / S.card := by
    rw [ht, eq_div_iff hSc, tsub_mul, div_mul_cancel₀ _ hSc, one_mul, ← hcardR,
      add_tsub_cancel_left]
  have hmeas : (S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, μ i =
      t • ((G.card : ℝ≥0∞)⁻¹ • ∑ i ∈ G, μ i) + (1 - t) • ((B.card : ℝ≥0∞)⁻¹ • ∑ i ∈ B, μ i) := by
    rw [← Finset.sum_filter_add_sum_filter_not S p μ, ← hG, ← hB, smul_add, h1t,
      ENNReal.smul_def t, ENNReal.smul_def ((B.card : ℝ≥0) / S.card), smul_smul, smul_smul]
    congr 2
    · rw [ht, ENNReal.coe_div hSc, ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv,
        mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hGc)
          (ENNReal.natCast_ne_top _), one_mul]
    · rw [ENNReal.coe_div hSc, ENNReal.coe_natCast, ENNReal.coe_natCast, div_eq_mul_inv,
        mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hBc)
          (ENNReal.natCast_ne_top _), one_mul]
  rw [hmeas]
  refine (KineticRiesz.Impl.LaneH.klDiv_mix_le t ht1).trans ?_
  have hBle := klDiv_avg_le ν μ B hBn
  have htG : ((t : ℝ≥0) : ℝ≥0∞) = (G.card / S.card : ℝ≥0∞) := by
    rw [ht, ENNReal.coe_div hSc, ENNReal.coe_natCast, ENNReal.coe_natCast]
  rw [htG, h1t]
  refine add_le_add le_rfl ?_
  calc (((B.card : ℝ≥0) / S.card : ℝ≥0) : ℝ≥0∞) *
        klDiv ((B.card : ℝ≥0∞)⁻¹ • ∑ i ∈ B, μ i) ν
      ≤ (((B.card : ℝ≥0) / S.card : ℝ≥0) : ℝ≥0∞) *
          ((B.card : ℝ≥0∞)⁻¹ * ∑ i ∈ B, klDiv (μ i) ν) := by gcongr
    _ = (S.card : ℝ≥0∞)⁻¹ * ∑ i ∈ B, klDiv (μ i) ν := by
      rw [ENNReal.coe_div hSc, ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.div_eq_inv_mul,
        mul_assoc, ← mul_assoc (B.card : ℝ≥0∞),
        ENNReal.mul_inv_cancel (by exact_mod_cast hBc) (ENNReal.natCast_ne_top _), one_mul]

end Mix

section Label

variable {d N : ℕ}

/-- `margLE k (symmLaw μ)` is the uniform average over `σ` of the laws of the labels
`σ (castLE i)`. -/
theorem margLE_symmLaw (k : ℕ) (hk : k ≤ N) (μ : Measure (Config d N)) :
    margLE k hk (symmLaw μ) =
      ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ •
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
          μ.map (fun Z : Config d N => fun i : Fin k => Z (σ (Fin.castLE hk i))) := by
  have hproj : Measurable (fun Z : Config d N => fun i : Fin k => Z (Fin.castLE hk i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hsum := Measure.map_finset_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin N))))
    (m := fun σ : Equiv.Perm (Fin N) => μ.map (fun Z : Config d N => Z ∘ σ))
    (f := fun Z : Config d N => fun i : Fin k => Z (Fin.castLE hk i)) (hf := hproj.aemeasurable)
  rw [margLE, symmLaw, Measure.map_smul, hsum, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Measure.map_map hproj (measurable_comp_perm σ)]
  rfl
  exact hproj.aemeasurable

/-- Fiv5a: the label-pattern bound.  For any predicate `p` on label permutations (e.g. "the `k`
sampled labels lie in different groups"), the fixed marginal of the permuted law is bounded by the
`p`-weighted entropy of the averaged good law plus the per-choice entropies of the bad choices,
each with weight `1/N!`. -/
theorem klDiv_margLE_symmLaw_le (k : ℕ) (hk : k ≤ N) (μ : Measure (Config d N))
    [IsProbabilityMeasure μ] (ν : Measure (Config d k)) [IsProbabilityMeasure ν]
    (p : Equiv.Perm (Fin N) → Prop) [DecidablePred p] :
    klDiv (margLE k hk (symmLaw μ)) ν ≤
      (((Finset.univ : Finset (Equiv.Perm (Fin N))).filter p).card /
          (Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞) *
        klDiv ((((Finset.univ : Finset (Equiv.Perm (Fin N))).filter p).card : ℝ≥0∞)⁻¹ •
          ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))).filter p,
            μ.map (fun Z : Config d N => fun i : Fin k => Z (σ (Fin.castLE hk i)))) ν +
      ((Finset.univ : Finset (Equiv.Perm (Fin N))).card : ℝ≥0∞)⁻¹ *
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun σ => ¬ p σ),
          klDiv (μ.map (fun Z : Config d N => fun i : Fin k => Z (σ (Fin.castLE hk i)))) ν := by
  rw [margLE_symmLaw]
  exact klDiv_avg_split_le ν
    (fun σ : Equiv.Perm (Fin N) =>
      μ.map (fun Z : Config d N => fun i : Fin k => Z (σ (Fin.castLE hk i))))
    Finset.univ Finset.univ_nonempty p

end Label

end KineticRiesz.Impl.LaneG.FailEnt
