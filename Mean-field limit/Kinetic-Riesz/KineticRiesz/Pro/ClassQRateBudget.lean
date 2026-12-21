module
public import KineticRiesz.Pro.ClassExpand
public import KineticRiesz.Pro.ClassDyadicBudget
/-! The exponent controlling Q on the exit mesh is independent of H and of the initial scale. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter Set
namespace KineticRiesz.Pro.Class
variable {d n : ℕ}

theorem retained_poly {bst C a : ℝ} (hbst : 0 < bst) (hC : 0 < C) (ha : 0 ≤ a)
    (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ k ∈ S, (n:ℝ)^(-B) ≤ bst/2^k) →
      ∑ k ∈ S, C * (1 + Real.log n)^C * (bst/2^k)^(-a) ≤ (n:ℝ)^(1+B*(a+1)) := by
  obtain ⟨M,hM,h⟩ := dyad_large hbst zero_lt_one ha
  filter_upwards [log_power_budget (r := B*(a+1)) (t := 1+B*(a+1)) (mul_pos hC hM) hC
    (by linarith), eventually_ge_atTop 1] with n hn hn'
  intro S hS
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have hl := Real.log_natCast_nonneg n
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (h _ S (by positivity) hS) (by positivity)).trans ?_
  rw [←Real.rpow_mul hn0.le,neg_mul_neg]
  convert hn using 1
  ring

theorem ordered_bound {V : Fin n → Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ i j, i ≠ j → |V i j| ≤ C) : |ordered V| ≤ n * C := by
  rw [ordered,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
  have h1 (i : Fin n) : |∑ j ∈ Finset.univ.erase i, V i j| ≤ n * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun j hj => hV i j (Finset.mem_erase.mp hj).1.symm)).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => hC)).trans ?_
    simp
  calc
    _ ≤ (n:ℝ)⁻¹ * ∑ _i : Fin n, n * C := mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h1 i)) (by positivity)
    _ = _ := by
      by_cases hn : n = 0
      · simp [hn]
      simp [←mul_assoc,hn]

theorem unordered_bound {V : Fin n → Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ i j, i ≠ j → |V i j| ≤ C) : |unordered V| ≤ n * C := by
  rw [unordered,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
  have h1 : |∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2), V p.1 p.2| ≤ ∑ _p : Fin n × Fin n, C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun p hp => hV p.1 p.2 (Finset.mem_filter.mp hp).2.ne)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hC)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)).trans ?_
  by_cases hn : n = 0
  · simp [hn]
  simp [←mul_assoc,hn]

theorem qRate_bound {V H : Fin n → Fin n → ℝ} {L : Fin n → Fin n → Pos d →L[ℝ] ℝ}
    {D : Fin n → Pos d} {e u : ℝ} (hn : 3 ≤ (n:ℝ)) (hu : 0 ≤ u)
    (hV : ∀ i j, i ≠ j → |V i j| ≤ (n:ℝ)^e)
    (hH : ∀ i j, i ≠ j → |H i j| ≤ (n:ℝ)^e)
    (hL : ∀ i j, i ≠ j → ‖L i j‖ ≤ (n:ℝ)^e)
    (hD : ∀ i, ‖D i‖ ≤ (n:ℝ)^u) :
    |qRate V H L D| ≤ (n:ℝ)^(2+e+u) := by
  have hn0 : (0:ℝ) < n := by linarith
  have hle : (1:ℝ) ≤ (n:ℝ)^u := Real.one_le_rpow (by linarith) hu
  have hC : 0 ≤ (n:ℝ)^e := by positivity
  have h1 := unordered_bound hC hV
  have h2 := unordered_bound hC hH
  have h3 : |ordered (fun i j => L i j (D i))| ≤ n * ((n:ℝ)^e*(n:ℝ)^u) :=
    ordered_bound (by positivity) (fun i j hij => by
      rw [←Real.norm_eq_abs]
      exact ((L i j).le_opNorm _).trans (mul_le_mul (hL i j hij) (hD i) (norm_nonneg _) hC))
  rw [qRate,Real.rpow_add hn0,Real.rpow_add hn0, Real.rpow_two]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3).trans ?_)
  calc
    _ ≤ 3 * n * ((n:ℝ)^e * (n:ℝ)^u) := by
      nlinarith [mul_le_mul_of_nonneg_left hle (mul_nonneg hn0.le hC)]
    _ ≤ (n:ℝ) * n * ((n:ℝ)^e * (n:ℝ)^u) := by gcongr
    _ = _ := by ring

#print axioms qRate_bound
#print axioms retained_poly
