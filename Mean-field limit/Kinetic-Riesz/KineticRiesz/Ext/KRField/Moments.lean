module

public import KineticRiesz.Ext.KRField.Initial
public import KineticRiesz.Frozen.LaneB.LemStats
public import KineticRiesz.Pro.MainCDeleteRaw

/-! Scalar moment bounds for the frozen initial fluctuation. For bounded tests,
apply the checked even-moment U-statistic estimate to the centered tensor product.
Handle the diagonal before passing to the norm. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter ProbabilityTheory MeasureTheory Topology Set
open scoped NNReal ENNReal

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {ρ g : Phase d → ℝ}

private theorem centered_diagonal (hN : 2 ≤ N) (a : Phase d → ℝ)
    (ha : ∀ z, |a z| ≤ 2) (Z : Config d N) :
    |(Real.sqrt N)⁻¹ * ∑ i, a (Z i)| ≤ |ustat (fun x y => a x * a y) Z| + 5 := by
  let U := ustat (fun x y => a x * a y) Z
  have hN' : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N from hN)
  have hid : (∑ i, a (Z i)) ^ 2 = ((N:ℝ)-1) * U + ∑ i, a (Z i) ^ 2 := by
    unfold U
    rw [MainC.ustat_nest, mul_inv_cancel_left₀ (by linarith), ← Finset.sum_add_distrib, sq,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum, Finset.filter_ne' Finset.univ i, sq]
    exact (Finset.sum_erase_add _ _ hi).symm
  have hdiag : (∑ i, a (Z i) ^ 2) ≤ (N : ℝ) * 4 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show a (Z i) ^ 2 ≤ 4 by nlinarith [(abs_le.mp (ha (Z i))).1,(abs_le.mp (ha (Z i))).2])
    simpa using h
  let z := (Real.sqrt N)⁻¹ * ∑ i, a (Z i)
  have hz : z ^ 2 ≤ |U| + 4 := by
    unfold z
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_mul_le_iff₀ (by linarith), hid]
    nlinarith [le_abs_self U, abs_nonneg U]
  change |z| ≤ |U| + 5
  nlinarith [sq_abs z, sq_nonneg (|z| - 1)]

private theorem centered_product (hf : IsProbDensity ρ) (hg : Measurable g)
    (hb : ∀ x, |g x| ≤ 1) :
    let a := fun x => g x - ∫ y, g y * ρ y
    let b := fun x y => a x * a y
    (∀ x, |a x| ≤ 2) ∧ IsCentered (densMeas ρ) (densMeas ρ) b := by
  haveI := densMeas_isProbabilityMeasure' hf
  intro a b
  have hm : Measurable a := hg.sub measurable_const
  have hi : Integrable g (densMeas ρ) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have h0 : ∫ x, a x ∂densMeas ρ = 0 := by
    unfold a
    rw [integral_sub hi (integrable_const _), integral_densMeas hf g, integral_const,
      probReal_univ,one_smul,sub_self]
  have h1 : |∫ y, g y * ρ y| ≤ 1 := by
    rw [← integral_densMeas hf g, ← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := densMeas ρ) (f := g)
      (C := 1) (Eventually.of_forall hb)
  have h2 (x) : |a x| ≤ 2 := (abs_sub _ _).trans (by linarith [hb x])
  refine ⟨h2,?_,Eventually.of_forall fun x => ?_,Eventually.of_forall fun y => ?_⟩
  · have hma : Measurable (Function.uncurry b) := by
      change Measurable fun p : Phase d × Phase d => a p.1 * a p.2
      fun_prop
    refine Integrable.of_bound hma.aestronglyMeasurable 4 (Eventually.of_forall fun p => ?_)
    change ‖a p.1 * a p.2‖ ≤ 4
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (h2 _) (h2 _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · simp [b,integral_const_mul,h0]
  · simp [b,integral_mul_const,h0]

private theorem centered_product_norm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 4)
    (p : ℝ≥0∞) : eLpNorm f p μ ≤ 4 := by
  simpa using eLpNorm_le_of_ae_bound (p := p) (μ := μ) (f := f) (C := 4)
    hf.aestronglyMeasurable (Eventually.of_forall hb)

theorem initFluct_moment (d j : ℕ) (hj : Even j) (hj2 : 2 ≤ j) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (ρ : Phase d → ℝ), IsProbDensity ρ →
      ∀ g : Phase d → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
        ∀ N, 2 ≤ N → ∫⁻ Z, ‖initFluct ρ N g Z‖ₑ ^ j ∂prodLaw ρ N ≤ B := by
  obtain ⟨C,hC⟩ := (lem_stats (d := d)).2.1 j hj hj2
  refine ⟨(ENNReal.ofReal C * (4 + 1 * 4 + 1 * 4) + 5) ^ j, by finiteness, ?_⟩
  intro ρ hf g hg hb N hN
  haveI := densMeas_isProbabilityMeasure' hf
  haveI := prodLaw_isProbabilityMeasure' hf N
  let μ := densMeas ρ
  let a := fun x => g x - ∫ y, g y * ρ y
  let b := fun x y => a x * a y
  have ha : ∀ x, |a x| ≤ 2 := (centered_product hf hg hb).1
  have hc : IsCentered μ μ b := (centered_product hf hg hb).2
  have hma : Measurable a := hg.sub measurable_const
  have hmb : Measurable (Function.uncurry b) := by
    change Measurable fun p : Phase d × Phase d => a p.1 * a p.2
    fun_prop
  have hbb (x y) : |b x y| ≤ 4 := by
    rw [show b x y = _ from rfl, abs_mul]
    exact (mul_le_mul (ha _) (ha _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hU : eLpNorm (ustat (N := N) b) j (prodLaw ρ N) ≤
      ENNReal.ofReal C * (4 + 1 * 4 + 1 * 4) := by
    refine (hC N μ b hc).trans (mul_le_mul_right (add_le_add (add_le_add ?_ ?_) ?_) _)
    · exact centered_product_norm _ hmb (fun p => hbb p.1 p.2) _
    · refine mul_le_mul' ?_ (max_le (essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_))
        (essSup_le_of_ae_le _ (Eventually.of_forall fun y => ?_)))
      · exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos hN' (by norm_num))
      · exact centered_product_norm _ (hmb.comp measurable_prodMk_left) (hbb x) _
      · exact centered_product_norm _ (hmb.comp measurable_prodMk_right) (fun x => hbb x y) _
    · exact mul_le_mul' (ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ hN'))
        (centered_product_norm _ hmb (fun p => hbb p.1 p.2) _)
  have him : Measurable (initFluct ρ N g) := by unfold initFluct; fun_prop
  have hUm : Measurable (ustat (N := N) b) := by unfold ustat b; fun_prop
  rw [← Impl.LemMom.eLpNorm_nat_pow _ _ him.aestronglyMeasurable j (by omega)]
  apply pow_le_pow_left₀ bot_le
  let U := ustat (N := N) b
  have hconst : eLpNorm (fun _ : Config d N => (5:ℝ)) j (prodLaw ρ N) ≤ 5 := by
    simpa using eLpNorm_le_of_ae_bound (p := (j:ℝ≥0∞)) (μ := prodLaw ρ N)
      (f := fun _ => (5:ℝ)) (C := 5) aestronglyMeasurable_const
      (Eventually.of_forall fun _ => by norm_num)
  have hU' : eLpNorm (fun Z => ‖U Z‖) j (prodLaw ρ N) ≤
      ENNReal.ofReal C * (4 + 1 * 4 + 1 * 4) := by
    rw [eLpNorm_norm U hUm.aestronglyMeasurable]
    exact hU
  refine le_trans (eLpNorm_mono (g := (fun Z => ‖U Z‖) + (fun _ => (5:ℝ))) him.aestronglyMeasurable ?_)
    ((eLpNorm_add_le (by exact_mod_cast (show 1 ≤ j by omega))).trans (add_le_add hU' hconst))
  intro Z
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity : 0 ≤ ‖U Z‖ + 5), Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact centered_diagonal hN a ha Z

#print axioms initFluct_moment
open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneB.LemStats

/-- Variance identity, adapted from the intermediate computation in
`KineticRiesz.Pro.MainC.sum_centered_L1` for unbounded square-integrable tests. -/
private theorem sum_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {g : X → ℝ} (hm : Measurable g) (h0 : ∫ x, g x ∂μ = 0)
    (hg : MemLp g 2 μ) (N : ℕ) :
    ∫⁻ Z, ‖∑ i, g (Z i)‖ₑ ^ 2 ∂Measure.pi (fun _ : Fin N => μ) =
      ENNReal.ofReal ((N:ℝ) * ∫ x, g x ^ 2 ∂μ) := by
  let P := Measure.pi (fun _ : Fin N => μ)
  let G := fun (Z : Fin N → X) => ∑ i, g (Z i)
  have hg' (i : Fin N) : MemLp (fun Z : Fin N → X => g (Z i)) 2 P :=
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => μ) i)
  have hG : MemLp G 2 P := memLp_finsetSum _ (fun i _ => hg' i)
  have hint (i j : Fin N) : Integrable (fun Z : Fin N → X => g (Z i) * g (Z j)) P :=
    (hg' i).integrable_mul (hg' j)
  have he (i : Fin N) : (∫ Z, ∑ j, g (Z i) * g (Z j) ∂P) = ∫ x, g x ^ 2 ∂μ := by
    rw [integral_finsetSum _ fun j _ => hint i j, Finset.sum_eq_single i]
    · simp_rw [← sq]
      exact integral_comp_eval μ i (hm.stronglyMeasurable.pow 2)
    · intro j _ hji
      exact integral_mul_eq_zero_of_centered (fun _ : Fin N => μ) i (hint i j)
        (fun Z y => by rw [Function.update_of_ne hji])
        (Eventually.of_forall fun Z => by simp only [Function.update_self,h0])
    · simp
  have hG2 : (∫ Z, G Z ^ 2 ∂P) = N * ∫ x, g x ^ 2 ∂μ := by
    simp only [G,sq]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j)),
      Finset.sum_congr rfl (fun i _ => he i),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [sq]
  rw [MainC.sq_lintegral hG, hG2]

theorem initFluct_second_le (hf : IsProbDensity ρ) (hg : Measurable g)
    (hL : MemLp g 2 (densMeas ρ)) (N : ℕ) :
    ∫⁻ Z, ‖initFluct ρ N g Z‖ₑ ^ 2 ∂prodLaw ρ N ≤ (eLpNorm g 2 (densMeas ρ)) ^ 2 := by
  haveI := densMeas_isProbabilityMeasure' hf
  let μ := densMeas ρ
  let m := ∫ y, g y * ρ y
  let a := fun x => g x - m
  have hi := hL.integrable (by norm_num)
  have hma : Measurable a := hg.sub measurable_const
  have hLa : MemLp a 2 μ := hL.sub (memLp_const _)
  have hmean : ∫ x, g x ∂μ = m := integral_densMeas hf g
  have h0 : ∫ x, a x ∂μ = 0 := by
    unfold a
    rw [integral_sub hi (integrable_const _), hmean, integral_const, probReal_univ,
      one_smul,sub_self]
  have hv : (∫ x, a x ^ 2 ∂μ) ≤ ∫ x, g x ^ 2 ∂μ := by
    have hex (x) : a x ^ 2 = g x ^ 2 - (2*m) * g x + m ^ 2 := by unfold a; ring
    simp_rw [hex]
    have hi' : Integrable (fun x => g x ^ 2 - (2*m) * g x) μ :=
      hL.integrable_sq.sub (hi.const_mul _)
    have hj : Integrable (fun x => g x ^ 2) μ := hL.integrable_sq
    have hk : Integrable (fun x => (2*m) * g x) μ := hi.const_mul _
    rw [integral_add hi' (integrable_const _),
      integral_sub hj hk, integral_const_mul, hmean,
      integral_const,probReal_univ,one_smul]
    nlinarith [sq_nonneg m]
  by_cases hn : N = 0
  · simp [hn,initFluct]
  have hn' : 0 < (N:ℝ) := by positivity
  change (∫⁻ Z, ‖(Real.sqrt N)⁻¹ * ∑ i, a (Z i)‖ₑ ^ 2 ∂Measure.pi
    (fun _ : Fin N => μ)) ≤ _
  simp_rw [enorm_mul, mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness), sum_sq μ hma h0 hLa,
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, inv_pow,
      Real.sq_sqrt hn'.le, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel_left₀ hn'.ne', ← Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hg.aestronglyMeasurable,
      MainC.sq_lintegral hL]
  exact ENNReal.ofReal_le_ofReal hv

#print axioms initFluct_second_le
end KineticRiesz.Pro.Fluct
