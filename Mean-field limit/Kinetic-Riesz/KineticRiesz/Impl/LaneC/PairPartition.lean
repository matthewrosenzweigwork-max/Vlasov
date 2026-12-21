module

public import KineticRiesz.Impl.LaneC.PairEliminate

/-! Iterate the Gram elimination all the way to the empty product. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Elimination
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {W : X → X → ℝ} {a η : ℝ} {m : ℕ}

def iid (μ : Measure X) (m : ℕ) : Measure (Fin m → X) := Measure.pi fun _ : Fin m => μ

instance iid_prob (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (iid μ m) := by unfold iid; infer_instance

omit [IsProbabilityMeasure μ] in
theorem Small.measPairs (h : Small μ W a) : Measurable (pairs (m := m) W) := by
  unfold pairs
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  by_cases hlt : i < j
  · simp only [ite_eq_left hlt]
    have hme : Measurable (fun z : Fin m → X => (z i, z j)) := by fun_prop
    exact h.meas.comp hme
  · simp only [ite_eq_right hlt]; exact measurable_const

theorem Small.weightInt (h : Small μ W a) (hη : 0 ≤ η) (m : ℕ) :
    Integrable (fun z => Real.exp (η * pairs W z)) (iid μ m) := by
  have hm : Measurable (fun z : Fin m → X => η * pairs W z) := measurable_const.mul h.measPairs
  refine Integrable.of_bound hm.exp.aestronglyMeasurable
    (Real.exp (η * ∑ _i : Fin m, ∑ _j : Fin m, a)) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hη
  unfold pairs
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · exact h.upper (z i) (z j)
  · exact h.pos.le

omit [IsProbabilityMeasure μ] in
theorem Small.pairs_uncons (h : Small μ W a) (y : X) (z : Fin m → X) :
    pairs W ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) 0).symm (y,z)) =
      (∑ i, W (z i) y) + pairs W z := by
  let v := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) 0).symm (y,z)
  have hv : v 0 = y := by simp [v, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hs (i : Fin m) : v i.succ = z i := by simp [v, MeasurableEquiv.piFinSuccAbove_symm_apply]
  change pairs W v = _
  unfold pairs
  rw [Fin.sum_univ_succ]
  have head : (∑ j, if (0 : Fin (m+1)) < j then W (v 0) (v j) else 0) = ∑ i, W (z i) y := by
    rw [Fin.sum_univ_succ]
    simp only [lt_self_iff_false, ite_false, Fin.succ_pos, ite_true, zero_add, hs, hv]
    exact Finset.sum_congr rfl fun i _ => h.symm y (z i)
  rw [head]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp [hs, Fin.succ_lt_succ_iff]

theorem Small.partition_aux (hη : 0 ≤ η) (m : ℕ)
    (hm : η * m ≤ 1) (ha : a + η * m / 16 ≤ 1 / 8) (h : Small μ W a) :
    (∫ z, Real.exp (η * pairs W z) ∂iid μ m) ≤ Real.exp (η * m) := by
  induction m generalizing a W with
  | zero => simp [pairs]
  | succ m ih =>
    have hm' : η * m ≤ 1 := by push_cast at hm; linarith
    have ha' : (a + η / 16) + η * m / 16 ≤ 1 / 8 := by push_cast at ha; linarith
    have hstep := h.advance hη (by nlinarith [show (0 : ℝ) ≤ m by positivity])
    have hi := ih hm' ha' hstep
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) 0
    have hmp : MeasurePreserving e.symm (μ.prod (iid μ m)) (iid μ (m+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm
    let F := fun p : X × (Fin m → X) => Real.exp (η * pairs W (e.symm p))
    have hf : Integrable F (μ.prod (iid μ m)) :=
      hmp.integrable_comp_of_integrable (h.weightInt hη _)
    rw [← hmp.integral_comp' (fun z => Real.exp (η * pairs W z)), integral_prod_symm F hf]
    have H (z : Fin m → X) :
        (∫ y, F (y,z) ∂μ) ≤ Real.exp η * Real.exp (η * pairs (step μ W η) z) := by
      simp only [F, e, h.pairs_uncons]
      exact h.eliminate hη hm' z
    refine (integral_mono hf.integral_prod_right
      ((hstep.weightInt hη m).const_mul (Real.exp η)) H).trans ?_
    change (∫ z, Real.exp η * Real.exp (η * pairs (step μ W η) z) ∂iid μ m) ≤ _
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hi (Real.exp_pos η).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_succ]
    linarith

/-- One fixed bound for every number of particles; the kernel may itself depend
on the number of particles if it obeys the same one-sided and square-row bounds. -/
theorem Small.uniform (h : Small μ W (1 / 16)) (N : ℕ) :
    (∫ z, Real.exp ((N : ℝ)⁻¹ * pairs W z) ∂iid μ N) ≤ Real.exp 1 := by
  have hN : (N : ℝ)⁻¹ * N ≤ 1 := by
    by_cases hz : (N : ℝ) = 0
    · simp [hz]
    · rw [inv_mul_cancel₀ hz]
  exact (Small.partition_aux (by positivity) N hN (by linarith) h).trans (Real.exp_le_exp.mpr hN)

end KineticRiesz.Impl.LaneC.Elimination
