module
public import KineticRiesz.LaneG.PerturbIface
public import KineticRiesz.LaneG.FailureCount
public import KineticRiesz.Impl.Deletion

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory  Set Filter Topology
open KineticRiesz.Impl.Deletion KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}


theorem pack_count {ι : Type*} (hd : 1 ≤ d) {B R : ℝ} (hB : 0 < B) (hR : B ≤ R)
    (x : ι → Pos d) (y : Pos d) (T : Finset ι) (hT : ∀ i ∈ T, ‖y - x i‖ ≤ R)
    (hsep : ∀ i ∈ T, ∀ k ∈ T, i ≠ k → 2 * B ≤ ‖x i - x k‖) :
    (T.card : ℝ) ≤ ((2:ℝ)^d / B^d) * R^d := by
  have hV := Metric.measure_ball_pos volume (0 : Pos d) one_pos
  rw [volume_ball_pos_eq hd 0 zero_le_one, one_pow, one_mul, ENNReal.ofReal_pos] at hV
  have hs : (⋃ i ∈ T, Metric.ball (x i) B) ⊆ Metric.ball y (2 * R) := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := Set.mem_iUnion₂.mp hz
    rw [Metric.mem_ball] at hzi ⊢
    have hy : dist (x i) y ≤ R := by rw [dist_comm,dist_eq_norm]; exact hT i hi
    linarith [dist_triangle z (x i) y]
  have hp : (T : Set ι).PairwiseDisjoint (fun i => Metric.ball (x i) B) := by
    intro i hi k hk hik
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    rw [Metric.mem_ball,dist_comm] at hz
    rw [Metric.mem_ball] at hz'
    have e := hsep i hi k hk hik
    rw [← dist_eq_norm] at e
    linarith [dist_triangle (x i) z (x k)]
  have h := measure_mono (μ := volume) hs
  rw [measure_biUnion_finset hp (fun _ _ => measurableSet_ball),
    volume_ball_pos_eq hd y (by linarith : 0 ≤ 2*R)] at h
  simp only [volume_ball_pos_eq hd _ hB.le, Finset.sum_const, nsmul_eq_mul] at h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg (by linarith) _) hV.le)] at h
  rw [← mul_assoc, mul_pow] at h
  have h' := le_of_mul_le_mul_right h hV
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < B^d)]
  exact h'


@[expose] def packK (d : ℕ) (s R : ℝ) := d / (d - s) * (2:ℝ)^d * R ^ ((d:ℝ)-s)

theorem pack_sum {ι : Type*} {s B R t : ℝ}
    (hs : 0 < s) (hsd : s < d) (hB : 0 < B) (hR : B ≤ R) (ht : 0 ≤ t)
    (x : ι → Pos d) (y : Pos d) (T : Finset ι)
    (hT : ∀ i ∈ T, B ≤ ‖y - x i‖ ∧ ‖y - x i‖ ≤ R)
    (hsep : ∀ i ∈ T, ∀ k ∈ T, i ≠ k → 2 * B ≤ ‖x i - x k‖) :
    ∑ i ∈ T, ‖y - x i‖ ^ (-(s+t)) ≤ packK d s R * B ^ (-((d:ℝ) + t)) := by
  have hd : 1 ≤ d := by exact_mod_cast (show (0:ℝ) < d from hs.trans hsd)
  have h := sum_rpow_neg_le_of_count T (fun i => ‖y - x i‖) hs hsd hB hR
    (A := (2:ℝ)^d / B^d) (b := 0) (by positivity) hT (by
      intro u hu
      rw [add_zero]
      exact pack_count hd hB hu.1 x y _ (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i hi k hk => hsep i (Finset.mem_filter.mp hi).1 k (Finset.mem_filter.mp hk).1))
  calc
    _ ≤ ∑ i ∈ T, ‖y - x i‖ ^ (-s) * B ^ (-t) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [neg_add, Real.rpow_add (hB.trans_le (hT i hi).1)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hB (hT i hi).1 (neg_nonpos.mpr ht)) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hB.le (-t))).trans_eq ?_
      rw [neg_add, Real.rpow_add hB, Real.rpow_neg hB.le (d : ℝ), Real.rpow_natCast, packK]
      ring

theorem pack_row {s B R t : ℝ}
    (hs : 0 < s) (hsd : s < d) (hB : 0 < B) (hR : B ≤ R) (ht : 0 ≤ t)
    (X : Config d (2*n)) (j : Fin (2*n)) (hb : ∀ i, ‖(X i).1‖ ≤ R/2)
    (hsep : ∀ i k, grpOf i ≠ grpOf k → 2 * B ≤ ‖(X i).1 - (X k).1‖) :
    ∑ k ∈ Finset.univ.filter (fun k => grpOf k ≠ grpOf j), ‖(X j).1 - (X k).1‖ ^ (-(s+t)) ≤
      2 * packK d s R * B ^ (-((d:ℝ) + t)) := by
  rw [Finset.sum_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Function.comp_apply, grpOf, Equiv.symm_apply_apply]
  rw [mul_assoc]
  apply le_trans (b := ∑ _i : Fin 2, packK d s R * B ^ (-((d:ℝ) + t)))
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_filter]
    refine pack_sum hs hsd hB hR ht (fun a : Fin n => (X (finProdFinEquiv (i,a))).1)
      (X j).1 _ ?_ ?_
    · intro a ha
      have hne : grpOf j ≠ grpOf (finProdFinEquiv (i,a)) := by
        simpa [grpOf] using Ne.symm (Finset.mem_filter.mp ha).2
      refine ⟨by linarith [hsep _ _ hne], ?_⟩
      exact (norm_sub_le _ _).trans (by linarith [hb j, hb (finProdFinEquiv (i,a))])
    · intro a _ b _ hab
      apply hsep
      simpa [grpOf]
  · simp

end KineticRiesz.Pro.Round
