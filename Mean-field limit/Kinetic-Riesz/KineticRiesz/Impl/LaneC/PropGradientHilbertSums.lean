module

public import KineticRiesz.Impl.LaneC.ShiftsKdiff

/-!
# prop:gradient G1: the dyadic sums of eq:hilbert (source l.2445-2453)

Internal lemmas of G2 (sec:gradient#hilbert). With `x_* = 1/2 - e ∈ (0, 1/2)`:
* `hilbert_sum_F`: `Σ_L min(L^{-e}, H^{-1/2} L^{x_*}) ≤ C H^{-e}` (split at `L = H`);
* `hilbert_sum_grad`: `Σ_{L ≥ M} (H^{1/2} L^{x_*-1} + L^{-e}) ≤ C H^{1/2} M^{x_*-1}` for `M ≤ H`.
The helper hypotheses `0 < e < 1/2` are discharged by the prop_gradient provider (LANES 41).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set KineticRiesz KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux

/-- G1, first line of l.2448-2450. -/
theorem hilbert_sum_F {e : ℝ} (he : 0 < e) (he2 : e < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 < H → ∀ S : Finset ℕ,
      ∑ m ∈ S, min (((2 : ℝ) ^ (-(m : ℝ))) ^ (-e))
        (H ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-(m : ℝ))) ^ xStar e) ≤ C * H ^ (-e) := by
  have hx : 0 < xStar e := by unfold xStar; linarith
  have h1 : (2 : ℝ) ^ (-xStar e) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-e) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨1 / (1 - (2 : ℝ) ^ (-xStar e)) + 1 / (1 - (2 : ℝ) ^ (-e)), by
    have : 0 < 1 - (2 : ℝ) ^ (-xStar e) := by linarith
    have : 0 < 1 - (2 : ℝ) ^ (-e) := by linarith
    positivity, fun H hH S => ?_⟩
  set L : ℕ → ℝ := fun m => (2 : ℝ) ^ (-(m : ℝ)) with hL
  have hLpos : ∀ m, 0 < L m := fun m => by positivity
  rw [← Finset.sum_filter_add_sum_filter_not S (fun m => L m ≤ H)]
  have hA : ∑ m ∈ S.filter (fun m => L m ≤ H), min ((L m) ^ (-e)) (H ^ (-(1 / 2 : ℝ)) * (L m) ^ xStar e)
      ≤ 1 / (1 - (2 : ℝ) ^ (-xStar e)) * H ^ (-e) := by
    calc _ ≤ ∑ m ∈ S.filter (fun m => L m ≤ H), H ^ (-(1 / 2 : ℝ)) * (L m) ^ xStar e :=
          Finset.sum_le_sum fun m _ => min_le_right _ _
      _ = H ^ (-(1 / 2 : ℝ)) * ∑ m ∈ S.filter (fun m => L m ≤ H), (L m) ^ xStar e := by
          rw [Finset.mul_sum]
      _ ≤ H ^ (-(1 / 2 : ℝ)) * (H ^ xStar e / (1 - (2 : ℝ) ^ (-xStar e))) := by
          gcongr
          exact dyadic_sum_pos_le hx hH _ fun m hm => (Finset.mem_filter.1 hm).2
      _ = 1 / (1 - (2 : ℝ) ^ (-xStar e)) * H ^ (-e) := by
          have : H ^ (-(1 / 2 : ℝ)) * H ^ xStar e = H ^ (-e) := by
            rw [← Real.rpow_add hH]; unfold xStar; ring_nf
          rw [← this]; ring
  have hB : ∑ m ∈ S.filter (fun m => ¬ L m ≤ H), min ((L m) ^ (-e)) (H ^ (-(1 / 2 : ℝ)) * (L m) ^ xStar e)
      ≤ 1 / (1 - (2 : ℝ) ^ (-e)) * H ^ (-e) := by
    calc _ ≤ ∑ m ∈ S.filter (fun m => ¬ L m ≤ H), (L m) ^ (-e) :=
          Finset.sum_le_sum fun m _ => min_le_left _ _
      _ ≤ H ^ (-e) / (1 - (2 : ℝ) ^ (-e)) :=
          dyadic_sum_neg (by linarith) hH _ fun m hm => (not_le.1 (Finset.mem_filter.1 hm).2).le
      _ = _ := by ring
  calc _ ≤ 1 / (1 - (2 : ℝ) ^ (-xStar e)) * H ^ (-e) + 1 / (1 - (2 : ℝ) ^ (-e)) * H ^ (-e) :=
        add_le_add hA hB
    _ = _ := by ring

/-- G1, second line of l.2451-2453 (uses `M ≤ H`). -/
theorem hilbert_sum_grad {e : ℝ} (he : 0 < e) (he2 : e < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ H M : ℝ, 0 < M → M ≤ H → ∀ S : Finset ℕ,
      (∀ m ∈ S, M ≤ (2 : ℝ) ^ (-(m : ℝ))) →
      ∑ m ∈ S, (H ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ (xStar e - 1) +
        ((2 : ℝ) ^ (-(m : ℝ))) ^ (-e)) ≤ C * (H ^ (1 / 2 : ℝ) * M ^ (xStar e - 1)) := by
  have hq1 : xStar e - 1 < 0 := by unfold xStar; linarith
  have h1 : (2 : ℝ) ^ (xStar e - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hq1
  have h2 : (2 : ℝ) ^ (-e) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have c1 : 0 < 1 - (2 : ℝ) ^ (xStar e - 1) := by linarith
  have c2 : 0 < 1 - (2 : ℝ) ^ (-e) := by linarith
  refine ⟨1 / (1 - (2 : ℝ) ^ (xStar e - 1)) + 1 / (1 - (2 : ℝ) ^ (-e)), by positivity,
    fun H M hM hMH S hS => ?_⟩
  have hH : 0 < H := hM.trans_le hMH
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have a1 := dyadic_sum_neg hq1 hM S hS
  have a2 := dyadic_sum_neg (q := -e) (by linarith) hM S hS
  -- `M^{-e} = M^{x_*-1} M^{1/2} ≤ M^{x_*-1} H^{1/2}`
  have hMe : M ^ (-e) ≤ H ^ (1 / 2 : ℝ) * M ^ (xStar e - 1) := by
    have : M ^ (-e) = M ^ (1 / 2 : ℝ) * M ^ (xStar e - 1) := by
      rw [← Real.rpow_add hM]; unfold xStar; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hM.le hMH (by norm_num))
      (Real.rpow_nonneg hM.le _)
  have hH0 : 0 ≤ H ^ (1 / 2 : ℝ) := Real.rpow_nonneg hH.le _
  calc H ^ (1 / 2 : ℝ) * ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ (xStar e - 1) +
        ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ (-e)
      ≤ H ^ (1 / 2 : ℝ) * (M ^ (xStar e - 1) / (1 - (2 : ℝ) ^ (xStar e - 1))) +
        M ^ (-e) / (1 - (2 : ℝ) ^ (-e)) := add_le_add (mul_le_mul_of_nonneg_left a1 hH0) a2
    _ ≤ H ^ (1 / 2 : ℝ) * (M ^ (xStar e - 1) / (1 - (2 : ℝ) ^ (xStar e - 1))) +
        H ^ (1 / 2 : ℝ) * M ^ (xStar e - 1) / (1 - (2 : ℝ) ^ (-e)) := by gcongr
    _ = _ := by ring

end KineticRiesz.Impl.LaneC.PropGradientAux
