module

public import KineticRiesz.Pro.ClassSameCov

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneB.LemStats

variable {n : ℕ} {E : Type*} [MeasurableSpace E]

def offPairs (n : ℕ) := touchPairs (Finset.univ : Finset (Fin n))

theorem mem_offPairs {p : Fin n × Fin n} : p ∈ offPairs n ↔ p.1 ≠ p.2 := by
  simp [offPairs,touchPairs]

theorem offPairs_card (n : ℕ) : ((offPairs n).card:ℝ) ≤ (n : ℝ)^2 := by
  have h : (offPairs n).card ≤ n^2 := by simpa [sq] using Finset.card_le_univ (offPairs n)
  exact_mod_cast h

theorem diagonal_eq (f : Fin n → Fin n → ℝ) :
    diagonal f = ((n:ℝ)^2)⁻¹ * ∑ p ∈ offPairs n, f p.1 p.2 := by
  simp only [diagonal,offPairs,touchPairs,Finset.sum_filter,Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.filter_ne', Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by
    by_cases h : i = j
    · simp [h]
    · simp [h,Ne.symm h]

variable (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

theorem pairs_square {B : Fin n → Fin n → E → E → ℝ}
    (hB : ∀ i j, i ≠ j → Measurable (Function.uncurry (B i j)))
    {C : ℝ} (hC : ∀ i j, i ≠ j → ∀ x y, |B i j x y| ≤ C)
    (hZ : ∀ p ∈ offPairs n, ∫ x, pairEval B p x ∂Measure.pi μ = 0) :
    Integrable (fun x => (∑ p ∈ offPairs n, pairEval B p x)^2) (Measure.pi μ) ∧
    ∫ x, (∑ p ∈ offPairs n, pairEval B p x)^2 ∂Measure.pi μ ≤ 4*n^3*C^2 := by
  let X := pairEval B
  let S := offPairs n
  let P := Measure.pi μ
  have hb (p q) (hp : p ∈ S) (hq : q ∈ S) (x) : ‖X p x * X q x‖ ≤ C^2 := by
    rw [Real.norm_eq_abs,abs_mul,sq]
    exact mul_le_mul (hC _ _ (mem_offPairs.mp hp) _ _) (hC _ _ (mem_offPairs.mp hq) _ _)
      (abs_nonneg _) (le_trans (abs_nonneg _) (hC _ _ (mem_offPairs.mp hp) (x p.1) (x p.2)))
  have hi (p q) (hp : p ∈ S) (hq : q ∈ S) :
      Integrable (fun x => X p x * X q x) P :=
    Integrable.of_bound ((pairEval_meas (hB _ _ (mem_offPairs.mp hp))).mul
      (pairEval_meas (hB _ _ (mem_offPairs.mp hq)))).aestronglyMeasurable _
      (Eventually.of_forall (hb _ _ hp hq))
  have e : ∀ z, (∑ p ∈ S, X p z) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, X p z * X q z := by
    intro z; rw [sq, Finset.sum_mul_sum]
  change Integrable (fun x => (∑ p ∈ S, X p x)^2) P ∧
    ∫ x, (∑ p ∈ S, X p x)^2 ∂P ≤ _
  simp_rw [e]
  have hi' (p) (hp : p ∈ S) := integrable_finsetSum S (f := fun q z => X p z * X q z)
    (fun q hq => hi _ _ hp hq)
  refine ⟨integrable_finsetSum S hi',?_⟩
  rw [integral_finsetSum S hi']
  refine (Finset.sum_le_sum (g := fun _ => 4*n*C^2) fun p hp => ?_).trans ?_
  · rw [integral_finsetSum S (f := fun q z => X p z * X q z) fun q hq => hi _ _ hp hq]
    let R := touchPairs {p.1,p.2}
    have hr : R ⊆ S := fun q hq => mem_offPairs.mpr (Finset.mem_filter.mp hq).2.1
    rw [← Finset.sum_subset hr (f := fun q => ∫ z, X p z * X q z ∂P) (by
      intro q hq hqr
      have hh : q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2 := by
        simp only [R,touchPairs,Finset.mem_filter,Finset.mem_univ,
          true_and,Finset.mem_insert,Finset.mem_singleton] at hqr
        have hh := mem_offPairs.mp hq
        tauto
      exact disjoint_pair_cov μ (mem_offPairs.mp hp) hh.1 hh.2.2.1 hh.2.1 hh.2.2.2
        (hB _ _ (mem_offPairs.mp hp)) (hC _ _ (mem_offPairs.mp hp)) (hZ _ hp) (hi _ _ hp hq))]
    refine (Finset.sum_le_sum (g := fun _ => C^2) fun q hq => ?_).trans ?_
    · refine (integral_mono (hi _ _ hp (hr hq)) (integrable_const (C^2)) (fun x =>
        le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact hb _ _ hp (hr hq) x))).trans ?_
      simp
    · rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hcard : (({p.1,p.2} : Finset (Fin n)).card : ℝ) ≤ 2 := by
        simp [Finset.card_insert_of_notMem (show p.1 ∉ ({p.2} : Finset (Fin n)) by simpa using mem_offPairs.mp hp)]
      exact (touchPairs_card _).trans ((mul_le_mul_of_nonneg_left hcard (by positivity)).trans
        (by ring_nf; exact le_rfl))
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (offPairs_card n) (by positivity)).trans (by ring_nf; exact le_rfl)

end KineticRiesz.Pro.Class
