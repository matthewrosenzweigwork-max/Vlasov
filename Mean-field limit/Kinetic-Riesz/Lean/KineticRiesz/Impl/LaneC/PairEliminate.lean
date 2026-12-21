module

public import KineticRiesz.Impl.LaneC.GramAdvance

/-! An elementary partition estimate. The sum runs over unordered pairs.
No lower pointwise bound on W, small inverse temperature or scaling with
the reduced system size is used. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Elimination
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {W : X → X → ℝ} {a η : ℝ} {m : ℕ}

def pairs (W : X → X → ℝ) (z : Fin m → X) : ℝ :=
  ∑ i, ∑ j, if i < j then W (z i) (z j) else 0

omit [MeasurableSpace X] in
theorem split_pairs (z : Fin m → X) (h : ∀ x y, W x y = W y x) :
    ∑ i, ∑ j, W (z i) (z j) = (∑ i, W (z i) (z i)) + 2 * pairs W z := by
  let B := fun i j : Fin m => if i < j then W (z i) (z j) else 0
  have he (i j : Fin m) : W (z i) (z j) =
      (if i = j then W (z i) (z i) else 0) + B i j + B j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [B, hij, not_lt.mpr hij.le, hij.ne]
    · simp [B]
    · simp [B, hji, not_lt.mpr hji.le, hji.ne', h (z i) (z j)]
  have he' : (∑ i, ∑ j, B j i) = pairs W z := by rw [Finset.sum_comm]; rfl
  calc
    _ = ∑ i, ∑ j, ((if i = j then W (z i) (z i) else 0) + B i j + B j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, he', show (∑ i, ∑ j, B i j) = pairs W z from rfl]
      ring

theorem pairs_step (μ : Measure X) (W : X → X → ℝ) (η : ℝ) (z : Fin m → X) :
    pairs (step μ W η) z = pairs W z + 4 * η * pairs (gram μ W) z := by
  unfold pairs step
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j <;> simp [hij]

theorem exp_upper {t : ℝ} (ht : t ≤ 1 / 2) : Real.exp t ≤ 1 + t + 2 * t ^ 2 := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 1 - t by linarith)
  nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith)]

theorem Small.rowExp (h : Small μ W a) (hη : 0 ≤ η)
    (hm : η * m ≤ 1) (z : Fin m → X) :
    (∫ y, Real.exp (η * ∑ i, W (z i) y) ∂μ) ≤
      Real.exp (2 * η ^ 2 * ∑ i, ∑ j, gram μ W (z i) (z j)) := by
  let t := fun y => η * ∑ i, W (z i) y
  have ht (y : X) : t y ≤ 1 / 2 := by
    calc
      _ ≤ η * ∑ _i : Fin m, (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h.upper (z i) y).trans h.size) hη
      _ ≤ _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
  have hi : Integrable t μ := (integrable_finsetSum _ fun i _ => h.rowInt (z i)).const_mul _
  have hz : ∫ y, t y ∂μ = 0 := by
    unfold t
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => h.rowInt (z i))]
    simp [h.avg]
  have heq : (fun y => t y ^ 2) =
      fun y => η ^ 2 * ∑ i, ∑ j, W (z i) y * W (z j) y := by
    funext y
    unfold t
    rw [mul_pow, pow_two (∑ i, W (z i) y), Finset.sum_mul_sum]
  have hs : Integrable (fun y => t y ^ 2) μ := by
    rw [heq]
    exact (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => h.productInt (z i) (z j)).const_mul _
  have hs' : (∫ y, t y ^ 2 ∂μ) = η ^ 2 * ∑ i, ∑ j, gram μ W (z i) (z j) := by
    rw [heq, integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => h.productInt (z i) (z j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h.productInt (z i) (z j)]
    rfl
  have htm : Measurable t :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => h.row (z i))
  have hex : Integrable (fun y => Real.exp (t y)) μ :=
    Integrable.of_bound htm.exp.aestronglyMeasurable (Real.exp (1 / 2)) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (ht y))
  have H := integral_mono hex (((integrable_const 1).add hi).add (hs.const_mul 2))
    (fun y => exp_upper (ht y))
  change (∫ y, Real.exp (t y) ∂μ) ≤ ∫ y, 1 + t y + 2 * t y ^ 2 ∂μ at H
  have hs1 : Integrable (fun y => 1 + t y) μ := (integrable_const 1).add hi
  rw [integral_add hs1 (hs.const_mul 2),
    integral_add (integrable_const 1) hi, integral_const, probReal_univ, one_smul,
    hz, integral_const_mul, hs'] at H
  refine H.trans (le_trans (le_of_eq ?_) (Real.add_one_le_exp _))
  ring

theorem Small.eliminate (h : Small μ W a) (hη : 0 ≤ η)
    (hm : η * m ≤ 1) (z : Fin m → X) :
    (∫ y, Real.exp (η * ((∑ i, W (z i) y) + pairs W z)) ∂μ) ≤
      Real.exp η * Real.exp (η * pairs (step μ W η) z) := by
  have hgs (x y : X) : gram μ W x y = gram μ W y x :=
    integral_congr_ae (ae_of_all _ fun t => mul_comm (W x t) (W y t))
  have hg (x : X) : gram μ W x x ≤ 1 / 64 :=
    (le_of_abs_le (h.gramBound x x)).trans (by nlinarith [h.size, h.pos])
  have hd : (∑ i, gram μ W (z i) (z i)) ≤ (m : ℝ) * (1 / 64) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hg (z i)))
  have hcost : 2 * η ^ 2 * (∑ i, gram μ W (z i) (z i)) ≤ η := by
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg η), mul_le_mul_of_nonneg_left hm hη]
  have ex (y : X) : Real.exp (η * ((∑ i, W (z i) y) + pairs W z)) =
      Real.exp (η * ∑ i, W (z i) y) * Real.exp (η * pairs W z) := by
    rw [mul_add, Real.exp_add]
  simp_rw [ex]
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right (h.rowExp hη hm z) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, split_pairs z hgs, pairs_step]
  linarith

end KineticRiesz.Impl.LaneC.Elimination

