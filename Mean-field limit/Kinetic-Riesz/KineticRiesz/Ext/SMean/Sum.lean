module
public import KineticRiesz.Impl.LaneC.ShiftsKdiff
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter Topology
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Impl.LaneC.ShiftsAux

private theorem geometric_tail {q : ℝ} (hq : 0 < q) (a m : ℕ → ℕ)
    (ha : Tendsto a atTop atTop) :
    Tendsto (fun N => ∑ j ∈ Finset.Ico (a N) (m N), ((1/2:ℝ)^j)^q) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N => (1/2:ℝ)^(a N)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).comp ha
  have h2 : Tendsto (fun N => ((1/2:ℝ)^(a N))^q / (1-2^(-q:ℝ))) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hq.ne',zero_div] using
      (h1.rpow_const (Or.inr hq.le)).div_const (1-2^(-q:ℝ))
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => by positivity) (fun N => ?_) h2
  have h := dyadic_sum_pos_le hq (M := (1/2:ℝ)^(a N)) (by positivity)
    (Finset.Ico (a N) (m N)) (fun j hj => by
      rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div,inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hj).1))
  simpa only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div,inv_pow] using h

theorem dyadic_summability {δ γ u ρ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hu : 0 < u)
    (hρ : 0 < ρ) (huρ : 1/2 < u*ρ) (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) :
    ∃ m : ℕ → ℕ, (∀ N, a N ≤ m N) ∧
      (∀ N ≥ 2, ∀ j ∈ Finset.Ico (a N) (m N), (N:ℝ)^(-u) ≤ (1/2:ℝ)^j) ∧
      Tendsto (fun N : ℕ => Real.sqrt N * ((1/2:ℝ)^(m N))^ρ) atTop (𝓝 0) ∧
      Tendsto (fun N => ∑ j ∈ Finset.Ico (a N) (m N),
        (((1/2:ℝ)^j)^δ + (N:ℝ)^(-γ))) atTop (𝓝 0) := by
  classical
  have hex (N : ℕ) : ∃ n : ℕ, a N ≤ n ∧ (2 ≤ N → (1/2:ℝ)^n ≤ (N:ℝ)^(-u)) := by
    by_cases hN : 2 ≤ N
    · have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
      exact ((eventually_ge_atTop (a N)).and
        (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num)).eventually (gt_mem_nhds (by positivity : 0 < (N:ℝ)^(-u)))).mono
          (fun _ h _ => h.le))).exists
    · exact ⟨a N,le_rfl,fun h => (hN h).elim⟩
  let m : ℕ → ℕ := fun N => Nat.find (hex N)
  have hs (N) (hN : 2 ≤ N) (j) (hj : j ∈ Finset.Ico (a N) (m N)) :
      (N:ℝ)^(-u) ≤ (1/2:ℝ)^j := by
    by_contra! h
    exact Nat.find_min (hex N) (Finset.mem_Ico.mp hj).2 ⟨(Finset.mem_Ico.mp hj).1,fun _ => h.le⟩
  refine ⟨m,fun N => (Nat.find_spec (hex N)).1,hs,?_,?_⟩
  · have h0 : Tendsto (fun N : ℕ => (N:ℝ)^(-(u*ρ-1/2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h0
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      ((Nat.find_spec (hex N)).2 hN) hρ.le) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_add hp]
    ring_nf
  · have h0 := (geometric_tail hδ a m ha).add (geometric_tail (div_pos hγ hu) a m ha)
    rw [zero_add] at h0
    refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => by positivity)
      ?_ h0
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.sum_add_distrib]
    apply add_le_add le_rfl
    refine Finset.sum_le_sum fun j hj => ?_
    have h := Real.rpow_le_rpow (by positivity) (hs N hN j hj) (div_pos hγ hu).le
    rw [← Real.rpow_mul (by positivity : 0 ≤ (N:ℝ)),show -u * (γ/u) = -γ by field_simp] at h
    exact h
#print axioms dyadic_summability
end KineticRiesz.Pro.Tagged
