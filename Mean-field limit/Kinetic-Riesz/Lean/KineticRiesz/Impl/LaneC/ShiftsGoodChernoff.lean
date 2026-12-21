module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import KineticRiesz.Frozen.LaneC.Sec2.DensAt
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Frozen.Shared.IsProbDensity

/-!
# S2 (eq:good) generic probability: Chernoff bounds for i.i.d. coordinates (l.1932-1945)
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set KineticRiesz KineticRiesz.LaneC.Sec2
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `f_t dz` is a probability measure (mass conservation along the characteristic flow). -/
theorem isProbabilityMeasure_densAt {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hf : IsWeightedCharSol K w f₀ T f Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IsProbabilityMeasure (densAt f t) := by
  constructor
  unfold densAt
  rw [← hf.pushforward t ht, Measure.map_apply (hf.flow_continuous t ht).measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf₀.1.2.1 (Filter.Eventually.of_forall hf₀.1.1), hf₀.1.2.2,
    ENNReal.ofReal_one]

/-- Convexity of `exp` on `[0,1]` with `e ≤ 3`. -/
theorem exp_le_one_add_two_mul {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.exp y ≤ 1 + 2 * y := by
  have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (sub_nonneg.2 h1) h0
    (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hc
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  nlinarith

/-- The exponential moment of one bounded coordinate. -/
theorem integral_exp_div_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X → ℝ} (hF : Measurable F) {B m : ℝ} (hB : 0 < B) (hF0 : ∀ x, 0 ≤ F x)
    (hFB : ∀ x, F x ≤ B) (hm : ∫ x, F x ∂μ ≤ m) :
    ∫ x, Real.exp (F x / B) ∂μ ≤ Real.exp (2 * m / B) := by
  have hFi : Integrable F μ := (integrable_const B).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hF0 x)]; exact hFB x)
  have hpt : ∀ x, Real.exp (F x / B) ≤ 1 + 2 * (F x / B) := fun x =>
    exp_le_one_add_two_mul (div_nonneg (hF0 x) hB.le) ((div_le_one hB).2 (hFB x))
  have hGi : Integrable (fun x => 1 + 2 * (F x / B)) μ :=
    (integrable_const 1).add ((hFi.div_const B).const_mul 2)
  have hEi : Integrable (fun x => Real.exp (F x / B)) μ :=
    hGi.mono' ((hF.div_const B).exp).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt x)
  refine (integral_mono hEi hGi hpt).trans ?_
  rw [integral_add (integrable_const 1) ((hFi.div_const B).const_mul 2), integral_const_mul,
    integral_div, integral_const, probReal_univ, one_smul]
  have h1 : 1 + 2 * (m / B) ≤ Real.exp (2 * m / B) := by
    have := Real.add_one_le_exp (2 * m / B); rw [mul_div_assoc] at this ⊢; linarith
  have h2 : (∫ x, F x ∂μ) / B ≤ m / B := div_le_div_of_nonneg_right hm hB.le
  linarith

/-- **Chernoff bound** for a sum of i.i.d. bounded coordinates (l.1934-1941). -/
theorem chernoff_pi {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ}
    (S : Finset (Fin n)) {F : X → ℝ} (hF : Measurable F) {B m : ℝ} (hB : 0 < B)
    (hF0 : ∀ x, 0 ≤ F x) (hFB : ∀ x, F x ≤ B) (hm : ∫ x, F x ∂μ ≤ m) (a : ℝ) :
    Measure.pi (fun _ : Fin n => μ) {x | a < ∑ k ∈ S, F (x k)} ≤
      ENNReal.ofReal (Real.exp ((-a + 2 * S.card * m) / B)) := by
  set P := Measure.pi (fun _ : Fin n => μ) with hP
  set φ : Fin n → X → ℝ := fun k y => if k ∈ S then Real.exp (F y / B) else 1 with hφ
  set G : (Fin n → X) → ℝ := fun x => ∏ k, φ k (x k) with hG
  have hGe : ∀ x, G x = Real.exp ((∑ k ∈ S, F (x k)) / B) := by
    intro x
    rw [Finset.sum_div, Real.exp_sum, hG]
    simp only [hφ]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have hφm : ∀ k, Measurable (φ k) := by
    intro k; simp only [hφ]; split_ifs
    · exact (hF.div_const B).exp
    · exact measurable_const
  have hGm : Measurable G := Finset.measurable_prod _ fun k _ => (hφm k).comp (measurable_pi_apply k)
  have hG0 : ∀ x, 0 ≤ G x := fun x => by rw [hGe]; exact (Real.exp_pos _).le
  have hGb : ∀ x, G x ≤ Real.exp (n * B / B) := by
    intro x; rw [hGe]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hB.le)
    calc ∑ k ∈ S, F (x k) ≤ ∑ _k ∈ S, B := Finset.sum_le_sum fun k _ => hFB _
      _ = S.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB.le
        exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  have hGi : Integrable G P := (integrable_const (Real.exp (n * B / B))).mono'
    hGm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hG0 x)]; exact hGb x)
  have hint : ∫ x, G x ∂P ≤ Real.exp (2 * S.card * m / B) := by
    rw [hG, hP, integral_fintype_prod_eq_prod (𝕜 := ℝ) φ]
    have hk : ∀ k, ∫ y, φ k y ∂μ = if k ∈ S then ∫ y, Real.exp (F y / B) ∂μ else 1 := by
      intro k; simp only [hφ]; split_ifs
      · rfl
      · simp
    simp_rw [hk]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    have hI := integral_exp_div_le μ hF hB hF0 hFB hm
    have hI0 : 0 ≤ ∫ y, Real.exp (F y / B) ∂μ := integral_nonneg fun y => (Real.exp_pos _).le
    calc (∫ y, Real.exp (F y / B) ∂μ) ^ S.card ≤ Real.exp (2 * m / B) ^ S.card :=
          pow_le_pow_left₀ hI0 hI _
      _ = Real.exp (2 * S.card * m / B) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hsub : {x | a < ∑ k ∈ S, F (x k)} ⊆ {x | Real.exp (a / B) ≤ G x} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rw [hGe]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right hx.le hB.le)
  have hmk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hG0) hGi (Real.exp (a / B))
  have hreal : P.real {x | Real.exp (a / B) ≤ G x} ≤
      Real.exp (-a / B) * Real.exp (2 * S.card * m / B) := by
    have he : 0 < Real.exp (a / B) := Real.exp_pos _
    have : P.real {x | Real.exp (a / B) ≤ G x} ≤ (∫ x, G x ∂P) / Real.exp (a / B) := by
      rw [le_div_iff₀ he, mul_comm]; exact hmk
    refine this.trans ?_
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm, neg_div]
    exact mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
  calc P {x | a < ∑ k ∈ S, F (x k)} ≤ P {x | Real.exp (a / B) ≤ G x} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {x | Real.exp (a / B) ≤ G x}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Real.exp ((-a + 2 * S.card * m) / B)) := by
        refine ENNReal.ofReal_le_ofReal (hreal.trans (le_of_eq ?_))
        rw [← Real.exp_add]; congr 1; ring

/-- Chernoff bound conditional on one coordinate `k` (the source at the centre of a grid ball,
l.1949-1951): the summands `φ (x k) (x k')`, `k' ∈ S ∌ k`, are i.i.d. given `x k`. -/
theorem chernoff_pi_cond {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {N : ℕ} (k : Fin N) (S : Finset (Fin N)) (hkS : k ∉ S) {φ : X → X → ℝ}
    (hφ : Measurable (Function.uncurry φ)) {B m : ℝ} (hB : 0 < B) (hφ0 : ∀ y x, 0 ≤ φ y x)
    (hφB : ∀ y x, φ y x ≤ B) (hm : ∀ y, ∫ x, φ y x ∂μ ≤ m) (a : ℝ) :
    Measure.pi (fun _ : Fin N => μ) {x | a < ∑ k' ∈ S, φ (x k) (x k')} ≤
      ENNReal.ofReal (Real.exp ((-a + 2 * S.card * m) / B)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := k.pos; omega⟩
  have hφy : ∀ y, Measurable (φ y) := fun y => hφ.comp (measurable_const.prodMk measurable_id)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) k with he
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) k).symm
  set A : Set (Fin (n + 1) → X) := {x | a < ∑ k' ∈ S, φ (x k) (x k')} with hA
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun k' _ => by
      have := hφ.comp ((measurable_pi_apply (X := fun _ : Fin (n + 1) => X) k).prodMk
        (measurable_pi_apply k'))
      exact this)
  have hsymm : ∀ p : X × (Fin n → X), e.symm p = Fin.insertNth (α := fun _ => X) k p.1 p.2 := fun p => by
    simp [he, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  set S' : Finset (Fin n) := Finset.univ.filter (fun j => k.succAbove j ∈ S) with hS'
  have hcard : S'.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun j => k.succAbove j) (fun j hj => ?_)
      (fun j _ j' _ h => Fin.succAbove_right_injective h)
    simp only [hS', Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hj
    exact hj
  have hsum : ∀ p : X × (Fin n → X), ∑ k' ∈ S, φ (e.symm p k) (e.symm p k') =
      ∑ j ∈ S', φ p.1 (p.2 j) := by
    intro p
    rw [hsymm]
    set G : Fin (n + 1) → ℝ := fun k' => φ (Fin.insertNth (α := fun _ => X) k p.1 p.2 k)
      (Fin.insertNth (α := fun _ => X) k p.1 p.2 k')
    calc ∑ k' ∈ S, G k' = ∑ k', if k' ∈ S then G k' else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = (if k ∈ S then G k else 0) + ∑ j, if k.succAbove j ∈ S then G (k.succAbove j) else 0 :=
          Fin.sum_univ_succAbove _ k
      _ = ∑ j ∈ S', G (k.succAbove j) := by rw [if_neg hkS, zero_add, Finset.sum_filter]
      _ = ∑ j ∈ S', φ p.1 (p.2 j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [G, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  calc Measure.pi (fun _ : Fin (n + 1) => μ) A
      = (μ.prod (Measure.pi fun _ : Fin n => μ)) (e.symm ⁻¹' A) := (hmp.measure_preimage_equiv A).symm
    _ = ∫⁻ y, (Measure.pi fun _ : Fin n => μ) (Prod.mk y ⁻¹' (e.symm ⁻¹' A)) ∂μ :=
        Measure.prod_apply (e.symm.measurable hAm)
    _ ≤ ∫⁻ _y, ENNReal.ofReal (Real.exp ((-a + 2 * S.card * m) / B)) ∂μ := by
        refine lintegral_mono fun y => ?_
        have hm0 : 0 ≤ m := (integral_nonneg (hφ0 y)).trans (hm y)
        have hsec : Prod.mk y ⁻¹' (e.symm ⁻¹' A) = {r : Fin n → X | a < ∑ j ∈ S', φ y (r j)} := by
          ext r
          simp only [mem_preimage, hA, mem_ofPred_eq]
          rw [hsum (y, r)]
        rw [hsec]
        refine (chernoff_pi μ S' (hφy y) hB (hφ0 y) (hφB y) (hm y) a).trans ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hB.le))
        have : (S'.card : ℝ) ≤ S.card := by exact_mod_cast hcard
        nlinarith
    _ = ENNReal.ofReal (Real.exp ((-a + 2 * S.card * m) / B)) := by
        rw [lintegral_const, measure_univ, mul_one]

end KineticRiesz.Impl.LaneC.ShiftsAux
