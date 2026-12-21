module
public import KineticRiesz.Pro.PrManyEnergyIdentity
public import KineticRiesz.Pro.ThMainOwn
public import KineticRiesz.Impl.LaneA.ThClassFbStep

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.LemEst
open KineticRiesz.Pro.Class (Vertex)
open scoped ENNReal NNReal

variable {d q n N : ℕ} {hq : 2*q ≤ d} {side : Fin n → Fin q → ℕ}

/-- Half-power domination applies at the exact logarithmic endpoint without
tightening the grid exponents. The negative logarithmic part is uniformly
bounded on the common compact support. -/
theorem abs_logPotential_dom (D : ℝ) (u : Pos d) (hu : ‖u‖ ≤ D) :
    |rieszPotential 0 u| ≤ rieszPotential (1/2:ℝ) u + max D 0 := by
  have hm : 0 ≤ max D 0 := le_max_right _ _
  by_cases he : u = 0
  · rw [he,potential_zero,potential_zero,abs_zero,zero_add]; exact hm
  have hn : 0 < ‖u‖ := norm_pos_iff.2 he
  rcases le_or_gt ‖u‖ 1 with hh | hh
  · have hp : 0 < ‖u‖ ^ (-((1:ℝ)/2)) := Real.rpow_pos_of_pos hn _
    have h := Real.log_le_sub_one_of_pos hp
    rw [Real.log_rpow hn] at h
    rw [rieszPotential,if_pos rfl,abs_neg,abs_of_nonpos (Real.log_nonpos hn.le hh)]
    rw [rieszPotential,if_neg (by norm_num : (1/2:ℝ) ≠ 0)]
    linarith
  · rw [rieszPotential,if_pos rfl,abs_neg,abs_of_nonneg (Real.log_nonneg hh.le)]
    have h := Real.log_le_sub_one_of_pos hn
    have hp := KineticRiesz.LaneG.rieszPotential_nonneg_of_pos (by norm_num : (0:ℝ)<1/2) u
    linarith only [h,hu,hp,le_max_left D 0]

/-- This substitution leaves all inequalities of eq:powers untouched. -/
theorem powers_half_of_zero (hqd : 0 < q) (hp : 2 ≤ d-q) {β η lam A A' A'' R θ : ℝ}
    (h : PowersCond (d-q) q 0 (orbitExcess d q 0) β η lam A A' A'' R θ) :
    PowersCond (d-q) q (1/2:ℝ) (orbitExcess d q (1/2)) β η lam A A' A'' R θ := by
  have hdq : (4:ℝ) ≤ (d:ℝ)+(q:ℝ) := by
    exact_mod_cast (show 4 ≤ d+q by omega)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast hqd
  have h₁ : orbitExcess d q (1/2) = 0 := by
    unfold orbitExcess; exact max_eq_right (by linarith)
  have h₀ : orbitExcess d q 0 = 0 := by unfold orbitExcess; exact max_eq_right (by linarith)
  rw [h₀] at h
  rw [h₁]
  unfold PowersCond at h ⊢
  simpa only [max_eq_right (show (1/2:ℝ) - (q:ℝ) ≤ 0 by linarith),
    max_eq_right (by linarith : (0:ℝ) - (q:ℝ) ≤ 0)] using h

theorem potential_abs_dom {s : ℝ} (hs0 : 0 ≤ s) {D : ℝ}
    (x : Pos d) (hx : ‖x‖ ≤ D) :
    |rieszPotential s x| ≤ rieszPotential (if s = 0 then 1/2 else s) x +
      (if s = 0 then max D 0 else 0) := by
  rcases hs0.eq_or_lt with h | h
  · subst s
    simpa using abs_logPotential_dom D x hx
  · simp only [if_neg h.ne',add_zero,
      abs_of_nonneg (KineticRiesz.LaneG.rieszPotential_nonneg_of_pos h x)]
    exact le_rfl

/-- Final deterministic same-grid physical term. The supplied own-force
estimate is invoked at the original positive order or half-power for logarithms.
This theorem keeps the real cutoff separate from the particle Hamiltonian. -/
theorem own_physical_abs (e : Fin N ≃ Vertex side) (hN : 0 < N)
    {s : ℝ} (hs0 : 0 ≤ s) (ξ : DataSp d q n side) {E D W : ℝ} (hE : 0 ≤ E)
    (hw : ∀ i, gridWeight N side i ≤ W)
    (hD : ∀ i (a b : GridIdx (side i)),
      ‖(arrayMap hq ξ ⟨i,a⟩).1-(arrayMap hq ξ ⟨i,b⟩).1‖ ≤ D)
    (hown : ∀ i (a : GridIdx (side i)),
      (N:ℝ)⁻¹ * ∑ b : GridIdx (side i), rieszPotential (if s = 0 then 1/2 else s)
        ((arrayMap hq ξ ⟨i,a⟩).1-(arrayMap hq ξ ⟨i,b⟩).1) ≤ E) :
    (N:ℝ)⁻¹ * ((N:ℝ)⁻¹ * ∑ i : Fin n, ∑ a : GridIdx (side i), ∑ b : GridIdx (side i),
      |rieszPotential s ((arrayMap hq ξ ⟨i,a⟩).1-(arrayMap hq ξ ⟨i,b⟩).1)|) ≤
      E + W * (if s = 0 then max D 0 else 0) := by
  let J := if s = 0 then max D 0 else 0
  have hJ : 0 ≤ J := by
    dsimp only [J]; split_ifs <;> positivity
  let U := fun (i : Fin n) (a b : GridIdx (side i)) =>
    (arrayMap hq ξ ⟨i,a⟩).1-(arrayMap hq ξ ⟨i,b⟩).1
  have hj (i : Fin n) (a : GridIdx (side i)) :
      (N:ℝ)⁻¹ * (∑ b : GridIdx (side i), |rieszPotential s (U i a b)|) ≤ E + W*J := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _ => potential_abs_dom hs0
      (U i a b) (hD i a b))) (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans ?_
    rw [Finset.sum_add_distrib,mul_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc]
    refine add_le_add (hown i a) (mul_le_mul_of_nonneg_right ?_ hJ)
    simpa [gridWeight,div_eq_mul_inv,mul_comm] using hw i
  have hstep :
      (N:ℝ)⁻¹ * (∑ i : Fin n, ∑ a : GridIdx (side i),
        (N:ℝ)⁻¹ * (∑ b : GridIdx (side i), |rieszPotential s (U i a b)|)) ≤
      (N:ℝ)⁻¹ * (∑ i : Fin n, ∑ _a : GridIdx (side i), (E+W*J)) :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun a _ => hj i a))) (by positivity)
  have hfactor :
      (∑ i : Fin n, ∑ a : GridIdx (side i),
        (N:ℝ)⁻¹ * (∑ b : GridIdx (side i), |rieszPotential s (U i a b)|)) =
      (N:ℝ)⁻¹ * (∑ i : Fin n, ∑ a : GridIdx (side i), ∑ b : GridIdx (side i),
        |rieszPotential s (U i a b)|) := by
    simp only [Finset.mul_sum]
  rw [hfactor] at hstep
  refine hstep.trans_eq ?_
  have hSigma : (∑ v : Vertex side, (E+W*J)) =
      ∑ i : Fin n, ∑ _a : GridIdx (side i), (E+W*J) := by
    exact Fintype.sum_sigma (fun _ : Vertex side => E+W*J)
  rw [← hSigma,Equiv.sum_comp e.symm (fun _ : Fin N => E+W*J),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hnR : (N : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hnR, one_mul]

end KineticRiesz.Pro.PrMany
