module

public import KineticRiesz.Impl.LaneB.LemStatsC

/-!
# lem:stats, clause (d), node S-d (part 1): eq:singlemoment in conditional form (lane B)

Source l.818-827 (eq:singlemoment, real `p ∈ [1,2]`), used conditionally in the proof of eq:triple
(l.836). `cond_singlemoment`: if each `h i` (`i ∈ A`) depends only on `z_i` and the coordinates
outside `A`, and is centered in `z_i` for a.e. value of the others, then
`E |∑_{i∈A} h_i|^p ≤ 2^p ∑_{i∈A} E |h_i|^p`. Route of the source: an independent copy, Jensen,
random signs (`avg_sgn_enorm_le`: `E_ε|∑ ε_i x_i|^p ≤ (∑ x_i²)^{p/2} ≤ ∑ |x_i|^p`), and
`|a - b|^p ≤ 2^{p-1}(|a|^p + |b|^p)`.
`mergeB`/`swapAtB` and their measure-preservation proofs are copied from the sealed
`KineticRiesz.Impl.LemMom` (lane B, lem:mom provider; `merge`, `swapAt`), whose bodies are not exposed.
Consumed by: lem:stats clause (d) only (LemStatsD2).
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneB.LemStats

/-- A sign. -/
@[expose] def sgnB (b : Bool) : ℝ := if b then 1 else -1

lemma sgnB_mul_self (b : Bool) : sgnB b * sgnB b = 1 := by cases b <;> simp [sgnB]

section signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_sgnB_mul_sgnB (i j : ι) (hij : i ≠ j) :
    ∑ ε : ι → Bool, sgnB (ε i) * sgnB (ε j) = 0 := by
  set σ : (ι → Bool) → (ι → Bool) := fun ε => Function.update ε i (!ε i) with hσ
  have hinv : Function.Involutive σ := by
    intro ε
    simp [σ]
  have e := Equiv.sum_comp hinv.toPerm (fun ε => sgnB (ε i) * sgnB (ε j))
  have hneg : ∀ ε, sgnB (σ ε i) * sgnB (σ ε j) = -(sgnB (ε i) * sgnB (ε j)) := by
    intro ε
    simp only [σ, Function.update_self, Function.update_of_ne hij.symm]
    cases ε i <;> cases ε j <;> simp [sgnB]
  simp only [Function.Involutive.coe_toPerm, hneg, Finset.sum_neg_distrib] at e
  linarith

lemma sum_sq_sgnB (A : Finset ι) (x : ι → ℝ) :
    ∑ ε : ι → Bool, (∑ i ∈ A, sgnB (ε i) * x i) ^ 2 =
      (Fintype.card (ι → Bool) : ℝ) * ∑ i ∈ A, x i ^ 2 := by
  calc ∑ ε : ι → Bool, (∑ i ∈ A, sgnB (ε i) * x i) ^ 2
      = ∑ ε : ι → Bool, ∑ i ∈ A, ∑ j ∈ A, x i * x j * (sgnB (ε i) * sgnB (ε j)) := by
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i ∈ A, ∑ j ∈ A, x i * x j * ∑ ε : ι → Bool, sgnB (ε i) * sgnB (ε j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ i ∈ A, x i * x i * (Fintype.card (ι → Bool) : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [sum_sgnB_mul_sgnB i j hji.symm, mul_zero])
          (fun h => absurd hi h)]
        simp [sgnB_mul_self]
    _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring

lemma rpow_finsetSum_le {κ : Type*} (A : Finset κ) (u : κ → ℝ) (hu : ∀ i, 0 ≤ u i) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : (∑ i ∈ A, u i) ^ r ≤ ∑ i ∈ A, u i ^ r := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    calc (u a + ∑ i ∈ s, u i) ^ r ≤ u a ^ r + (∑ i ∈ s, u i) ^ r :=
          Real.rpow_add_le_add_rpow (hu a) (Finset.sum_nonneg fun i _ => hu i) hr0.le hr1
      _ ≤ u a ^ r + ∑ i ∈ s, u i ^ r := by gcongr

/-- Random signs: `E_ε |∑ ε_i x_i|^p ≤ ∑ |x_i|^p` for `1 ≤ p ≤ 2` (l.825-826). -/
lemma avg_sgn_rpow_le (A : Finset ι) (x : ι → ℝ) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ((Fintype.card (ι → Bool) : ℝ))⁻¹ * ∑ ε : ι → Bool, |∑ i ∈ A, sgnB (ε i) * x i| ^ p ≤
      ∑ i ∈ A, |x i| ^ p := by
  have hp0 : 0 < p := by linarith
  set K : ℝ := (Fintype.card (ι → Bool) : ℝ) with hK
  have hK0 : 0 < K := by rw [hK]; exact_mod_cast Fintype.card_pos
  set S : (ι → Bool) → ℝ := fun ε => ∑ i ∈ A, sgnB (ε i) * x i with hS
  set a : ℝ := K⁻¹ * ∑ ε : ι → Bool, |S ε| ^ p with ha
  have ha0 : 0 ≤ a := by positivity
  have hq : 1 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
  have hjen := Real.rpow_arith_mean_le_arith_mean_rpow (s := Finset.univ)
    (fun _ : ι → Bool => K⁻¹) (fun ε => |S ε| ^ p) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hK, mul_inv_cancel₀ hK0.ne'])
    (fun _ _ => by positivity) hq
  have hpow : ∀ ε, (|S ε| ^ p) ^ (2 / p) = S ε ^ 2 := by
    intro ε
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne', Real.rpow_two, sq_abs]
  simp_rw [hpow] at hjen
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_sq_sgnB, ← mul_assoc, inv_mul_cancel₀ hK0.ne',
    one_mul] at hjen
  -- `a ≤ (∑ x_i²)^{p/2}`
  have h1 : a ≤ (∑ i ∈ A, x i ^ 2) ^ (p / 2) := by
    have e : a = (a ^ (2 / p)) ^ (p / 2) := by
      rw [← Real.rpow_mul ha0]
      field_simp
      simp
    rw [e]
    exact Real.rpow_le_rpow (by positivity) hjen (by positivity)
  refine h1.trans ?_
  calc (∑ i ∈ A, x i ^ 2) ^ (p / 2) ≤ ∑ i ∈ A, (x i ^ 2) ^ (p / 2) :=
        rpow_finsetSum_le A (fun i => x i ^ 2) (fun i => sq_nonneg _) (p / 2) (by positivity)
          (by linarith)
    _ = ∑ i ∈ A, |x i| ^ p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring

lemma avg_sgn_enorm_le (A : Finset ι) (x : ι → ℝ) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ((Fintype.card (ι → Bool) : ℝ≥0∞))⁻¹ * ∑ ε : ι → Bool, ‖∑ i ∈ A, sgnB (ε i) * x i‖ₑ ^ p ≤
      ∑ i ∈ A, ‖x i‖ₑ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hK0 : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  have e : ∀ y : ℝ, ‖y‖ₑ ^ p = ENNReal.ofReal (|y| ^ p) := fun y => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0]
  simp_rw [e]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    show ((Fintype.card (ι → Bool) : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal ((Fintype.card (ι → Bool) : ℝ)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos hK0, ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (avg_sgn_rpow_le A x p hp1 hp2)

end signs

/-- Jensen for `t ↦ t^p`, `p ≥ 1`, on a probability space. -/
lemma lintegral_rpow_jensen {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (f : α → ℝ) (hf : AEStronglyMeasurable f ν) (p : ℝ) (hp : 1 ≤ p) :
    (∫⁻ x, ‖f x‖ₑ ∂ν) ^ p ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := f) h1
  rw [eLpNorm_one_eq_lintegral_enorm hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp0.le] at h
  calc (∫⁻ x, ‖f x‖ₑ ∂ν) ^ p ≤ ((∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h hp0.le
    _ = _ := by rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']

section csm

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]
  (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

/-- Coordinatewise merge (copy of `LemMom.merge`). -/
@[expose] def mergeB (A : Finset ι) (z y : ι → E) : ι → E := fun l => if l ∈ A then y l else z l

/-- Coordinatewise swap (copy of `LemMom.swapAt`). -/
@[expose] def swapAtB (A : Finset ι) (ε : ι → Bool) (w : (ι → E) × (ι → E)) :
    (ι → E) × (ι → E) :=
  (fun l => if l ∈ A ∧ ε l = false then w.2 l else w.1 l,
   fun l => if l ∈ A ∧ ε l = false then w.1 l else w.2 l)

lemma measurePreserving_swapAtB (A : Finset ι) (ε : ι → Bool) :
    MeasurePreserving (swapAtB (E := E) A ε) ((Measure.pi μ).prod (Measure.pi μ))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
  classical
  have he := measurePreserving_arrowProdEquivProdArrow E E ι μ μ
  have hg : MeasurePreserving (fun (w : ι → E × E) l =>
      (if l ∈ A ∧ ε l = false then Prod.swap else id) (w l))
      (Measure.pi fun l => (μ l).prod (μ l)) (Measure.pi fun l => (μ l).prod (μ l)) := by
    refine measurePreserving_pi _ _ fun l => ?_
    split_ifs
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have hc := (he.comp hg).comp he.symm
  convert hc using 1
  funext w
  simp only [swapAtB, Function.comp_apply]
  ext l <;> by_cases h : l ∈ A ∧ ε l = false <;>
    simp [h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

lemma measurePreserving_mergeB (A : Finset ι) :
    MeasurePreserving (fun w : (ι → E) × (ι → E) => mergeB A w.1 w.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  classical
  have he := measurePreserving_arrowProdEquivProdArrow E E ι μ μ
  have hg : MeasurePreserving (fun (w : ι → E × E) l =>
      (if l ∈ A then Prod.snd else Prod.fst) (w l))
      (Measure.pi fun l => (μ l).prod (μ l)) (Measure.pi μ) := by
    refine measurePreserving_pi _ _ fun l => ?_
    split_ifs
    · exact measurePreserving_snd
    · exact measurePreserving_fst
  have hc := hg.comp he.symm
  convert hc using 1
  funext w
  ext l
  by_cases h : l ∈ A <;>
    simp [mergeB, h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

/-- eq:singlemoment, conditional form (l.818-827, l.836). -/
theorem cond_singlemoment (A : Finset ι) (h : ι → (ι → E) → ℝ) (p : ℝ) (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) (hm : ∀ i ∈ A, AEStronglyMeasurable (h i) (Measure.pi μ))
    (hdep : ∀ i ∈ A, ∀ z z' : ι → E, z i = z' i → (∀ l ∉ A, z l = z' l) → h i z = h i z')
    (hcent : ∀ i ∈ A, ∀ᵐ z ∂Measure.pi μ,
      Integrable (fun x => h i (Function.update z i x)) (μ i) ∧
        ∫ x, h i (Function.update z i x) ∂μ i = 0) :
    ∫⁻ z, ‖∑ i ∈ A, h i z‖ₑ ^ p ∂Measure.pi μ ≤
      2 ^ p * ∑ i ∈ A, ∫⁻ z, ‖h i z‖ₑ ^ p ∂Measure.pi μ := by
  have hp0 : 0 < p := by linarith
  set P := Measure.pi μ with hP
  have hmpM := measurePreserving_mergeB μ A
  have hmpF : MeasurePreserving (Prod.fst : (ι → E) × (ι → E) → ι → E) (P.prod P) P :=
    measurePreserving_fst
  set x : ι → (ι → E) × (ι → E) → ℝ := fun i w => h i w.1 - h i (mergeB A w.1 w.2) with hx
  set D : (ι → E) × (ι → E) → ℝ := fun w => ∑ i ∈ A, x i w with hD
  set Dε : (ι → Bool) → (ι → E) × (ι → E) → ℝ :=
    fun ε w => ∑ i ∈ A, sgnB (ε i) * x i w with hDε
  have hxm : ∀ i ∈ A, AEStronglyMeasurable (x i) (P.prod P) := fun i hi =>
    ((hm i hi).comp_measurePreserving hmpF).sub ((hm i hi).comp_measurePreserving hmpM)
  have hDm : AEStronglyMeasurable D (P.prod P) := Finset.aestronglyMeasurable_fun_sum A hxm
  have hDεm : ∀ ε, AEStronglyMeasurable (Dε ε) (P.prod P) := fun ε =>
    Finset.aestronglyMeasurable_fun_sum A fun i hi => (hxm i hi).const_mul _
  -- the merged copy integrates to zero
  have hint_merge : ∀ i ∈ A, ∀ z, Integrable (fun x => h i (Function.update z i x)) (μ i) →
      Integrable (fun y => h i (mergeB A z y)) P ∧
        ∫ y, h i (mergeB A z y) ∂P = ∫ x, h i (Function.update z i x) ∂μ i := by
    intro i hi z hzi
    have e : ∀ y, h i (mergeB A z y) = h i (Function.update z i (y i)) := by
      intro y
      refine hdep i hi _ _ ?_ ?_
      · simp [mergeB, hi]
      · intro l hl
        have hli : l ≠ i := fun h' => hl (h' ▸ hi)
        simp [mergeB, hl, hli]
    simp_rw [e]
    have hmp := measurePreserving_eval μ i
    refine ⟨hmp.integrable_comp_of_integrable hzi, ?_⟩
    have := integral_map (μ := P) (φ := Function.eval i) hmp.measurable.aemeasurable
      (f := fun x => h i (Function.update z i x))
      (by rw [hmp.map_eq]; exact hzi.aestronglyMeasurable)
    rw [hmp.map_eq] at this
    exact this.symm
  -- step 1: representation through an independent copy
  have key1 : ∀ᵐ z ∂P, ∑ i ∈ A, h i z = ∫ y, D (z, y) ∂P := by
    have hall := (Filter.eventually_all_finset A).2 hcent
    filter_upwards [hall] with z hz
    have hI : ∀ i ∈ A, Integrable (fun y => h i z - h i (mergeB A z y)) P := fun i hi =>
      (integrable_const _).sub (hint_merge i hi z (hz i hi).1).1
    show ∑ i ∈ A, h i z = ∫ y, ∑ i ∈ A, (h i z - h i (mergeB A z y)) ∂P
    rw [integral_finsetSum A (f := fun i y => h i z - h i (mergeB A z y)) hI]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_sub (integrable_const _) (hint_merge i hi z (hz i hi).1).1, integral_const,
      (hint_merge i hi z (hz i hi).1).2, (hz i hi).2]
    simp
  -- step 2: Jensen
  have hsec : ∀ᵐ z ∂P, AEStronglyMeasurable (fun y => D (z, y)) P := hDm.prodMk_left
  have step2 : ∀ᵐ z ∂P, ‖∑ i ∈ A, h i z‖ₑ ^ p ≤ ∫⁻ y, ‖D (z, y)‖ₑ ^ p ∂P := by
    filter_upwards [key1, hsec] with z hz hzm
    rw [hz]
    calc ‖∫ y, D (z, y) ∂P‖ₑ ^ p ≤ (∫⁻ y, ‖D (z, y)‖ₑ ∂P) ^ p :=
          ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) hp0.le
      _ ≤ _ := lintegral_rpow_jensen P _ hzm p hp1
  have hDp : AEMeasurable (fun w => ‖D w‖ₑ ^ p) (P.prod P) := hDm.aemeasurable.enorm.pow_const p
  have step3 : ∫⁻ z, ∫⁻ y, ‖D (z, y)‖ₑ ^ p ∂P ∂P = ∫⁻ w, ‖D w‖ₑ ^ p ∂(P.prod P) :=
    (lintegral_prod _ hDp).symm
  -- step 4: sign changes through coordinate swaps
  have hswap : ∀ ε w, D (swapAtB A ε w) = Dε ε w := by
    intro ε w
    simp only [hD, hDε, hx]
    refine Finset.sum_congr rfl fun i hi => ?_
    cases hε : ε i
    · have e1 : h i (swapAtB A ε w).1 = h i (mergeB A w.1 w.2) := by
        refine hdep i hi _ _ ?_ ?_
        · simp [swapAtB, mergeB, hi, hε]
        · intro l hl; simp [swapAtB, mergeB, hl]
      have e2 : h i (mergeB A (swapAtB A ε w).1 (swapAtB A ε w).2) = h i w.1 := by
        refine hdep i hi _ _ ?_ ?_
        · simp [swapAtB, mergeB, hi, hε]
        · intro l hl; simp [swapAtB, mergeB, hl]
      rw [e1, e2]; simp [sgnB]
    · have e1 : h i (swapAtB A ε w).1 = h i w.1 := by
        refine hdep i hi _ _ ?_ ?_
        · simp [swapAtB, hε]
        · intro l hl; simp [swapAtB, hl]
      have e2 : h i (mergeB A (swapAtB A ε w).1 (swapAtB A ε w).2) = h i (mergeB A w.1 w.2) := by
        refine hdep i hi _ _ ?_ ?_
        · simp [swapAtB, mergeB, hi, hε]
        · intro l hl; simp [swapAtB, mergeB, hl]
      rw [e1, e2]; simp [sgnB]
  have step4 : ∀ ε, ∫⁻ w, ‖D w‖ₑ ^ p ∂(P.prod P) = ∫⁻ w, ‖Dε ε w‖ₑ ^ p ∂(P.prod P) := by
    intro ε
    have hmp := measurePreserving_swapAtB μ A ε
    have := lintegral_map' (μ := P.prod P) (f := fun w => ‖D w‖ₑ ^ p) (g := swapAtB A ε)
      (by rw [hmp.map_eq]; exact hDp) hmp.measurable.aemeasurable
    rw [hmp.map_eq] at this
    rw [this]
    simp_rw [hswap]
  -- step 5: average over the signs
  set K : ℝ≥0∞ := (Fintype.card (ι → Bool) : ℝ≥0∞) with hK
  have hK0 : K ≠ 0 := by
    rw [hK]; exact_mod_cast (Fintype.card_pos (α := ι → Bool)).ne'
  have hKt : K ≠ ⊤ := ENNReal.natCast_ne_top _
  have havg : ∫⁻ w, ‖D w‖ₑ ^ p ∂(P.prod P) =
      K⁻¹ * ∑ ε : ι → Bool, ∫⁻ w, ‖Dε ε w‖ₑ ^ p ∂(P.prod P) := by
    simp_rw [← step4]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hK0 hKt, one_mul]
  have step5 : K⁻¹ * ∑ ε : ι → Bool, ∫⁻ w, ‖Dε ε w‖ₑ ^ p ∂(P.prod P) ≤
      ∑ i ∈ A, ∫⁻ w, ‖x i w‖ₑ ^ p ∂(P.prod P) := by
    have e1 : ∫⁻ w, ∑ ε : ι → Bool, ‖Dε ε w‖ₑ ^ p ∂(P.prod P) =
        ∑ ε : ι → Bool, ∫⁻ w, ‖Dε ε w‖ₑ ^ p ∂(P.prod P) :=
      lintegral_finsetSum' _ fun ε _ => (hDεm ε).aemeasurable.enorm.pow_const p
    have e2 : ∫⁻ w, ∑ i ∈ A, ‖x i w‖ₑ ^ p ∂(P.prod P) =
        ∑ i ∈ A, ∫⁻ w, ‖x i w‖ₑ ^ p ∂(P.prod P) :=
      lintegral_finsetSum' _ fun i hi => (hxm i hi).aemeasurable.enorm.pow_const p
    have e3 : ∫⁻ w, K⁻¹ * ∑ ε : ι → Bool, ‖Dε ε w‖ₑ ^ p ∂(P.prod P) =
        K⁻¹ * ∫⁻ w, ∑ ε : ι → Bool, ‖Dε ε w‖ₑ ^ p ∂(P.prod P) :=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hK0)
    rw [← e1, ← e3, ← e2]
    exact lintegral_mono fun w => avg_sgn_enorm_le A (fun i => x i w) p hp1 hp2
  -- step 6: `|a - b|^p ≤ 2^{p-1}(|a|^p + |b|^p)`
  have h2p : (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ p := by
    conv_rhs => rw [show p = (p - 1) + 1 by ring]
    rw [ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
  have step6 : ∀ i ∈ A, ∫⁻ w, ‖x i w‖ₑ ^ p ∂(P.prod P) ≤ 2 ^ p * ∫⁻ z, ‖h i z‖ₑ ^ p ∂P := by
    intro i hi
    have hF : AEMeasurable (fun z => ‖h i z‖ₑ ^ p) P := (hm i hi).aemeasurable.enorm.pow_const p
    have e1 : ∫⁻ w, ‖h i w.1‖ₑ ^ p ∂(P.prod P) = ∫⁻ z, ‖h i z‖ₑ ^ p ∂P := by
      have := lintegral_map' (μ := P.prod P) (f := fun z => ‖h i z‖ₑ ^ p) (g := Prod.fst)
        (by rw [hmpF.map_eq]; exact hF) hmpF.measurable.aemeasurable
      rw [hmpF.map_eq] at this; exact this.symm
    have e2 : ∫⁻ w, ‖h i (mergeB A w.1 w.2)‖ₑ ^ p ∂(P.prod P) = ∫⁻ z, ‖h i z‖ₑ ^ p ∂P := by
      have := lintegral_map' (μ := P.prod P) (f := fun z => ‖h i z‖ₑ ^ p)
        (g := fun w : (ι → E) × (ι → E) => mergeB A w.1 w.2)
        (by rw [hmpM.map_eq]; exact hF) hmpM.measurable.aemeasurable
      rw [hmpM.map_eq] at this; exact this.symm
    have hpt : ∀ w, ‖x i w‖ₑ ^ p ≤
        2 ^ (p - 1) * (‖h i w.1‖ₑ ^ p + ‖h i (mergeB A w.1 w.2)‖ₑ ^ p) := fun w =>
      (ENNReal.rpow_le_rpow enorm_sub_le hp0.le).trans
        (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp1)
    have hF1 : AEMeasurable (fun w : (ι → E) × (ι → E) => ‖h i w.1‖ₑ ^ p) (P.prod P) :=
      hF.comp_quasiMeasurePreserving hmpF.quasiMeasurePreserving
    calc ∫⁻ w, ‖x i w‖ₑ ^ p ∂(P.prod P)
        ≤ ∫⁻ w, 2 ^ (p - 1) * (‖h i w.1‖ₑ ^ p + ‖h i (mergeB A w.1 w.2)‖ₑ ^ p) ∂(P.prod P) :=
          lintegral_mono hpt
      _ = 2 ^ (p - 1) * (∫⁻ w, ‖h i w.1‖ₑ ^ p ∂(P.prod P) +
            ∫⁻ w, ‖h i (mergeB A w.1 w.2)‖ₑ ^ p ∂(P.prod P)) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)),
            lintegral_add_left' hF1]
      _ = 2 ^ p * ∫⁻ z, ‖h i z‖ₑ ^ p ∂P := by
          rw [e1, e2, ← two_mul, ← mul_assoc, h2p]
  calc ∫⁻ z, ‖∑ i ∈ A, h i z‖ₑ ^ p ∂P ≤ ∫⁻ z, ∫⁻ y, ‖D (z, y)‖ₑ ^ p ∂P ∂P :=
        lintegral_mono_ae step2
    _ = ∫⁻ w, ‖D w‖ₑ ^ p ∂(P.prod P) := step3
    _ = K⁻¹ * ∑ ε : ι → Bool, ∫⁻ w, ‖Dε ε w‖ₑ ^ p ∂(P.prod P) := havg
    _ ≤ ∑ i ∈ A, ∫⁻ w, ‖x i w‖ₑ ^ p ∂(P.prod P) := step5
    _ ≤ ∑ i ∈ A, 2 ^ p * ∫⁻ z, ‖h i z‖ₑ ^ p ∂P := Finset.sum_le_sum step6
    _ = 2 ^ p * ∑ i ∈ A, ∫⁻ z, ‖h i z‖ₑ ^ p ∂P := (Finset.mul_sum _ _ _).symm

end csm

end KineticRiesz.Impl.LaneB.LemStats
