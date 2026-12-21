module
public import KineticRiesz.Impl.LaneB.LemStatsB
public import KineticRiesz.Frozen.LemMom.UstatNonident

/-! Both orders of each pair, the contraction on the repeated index, and the distinct triple sum. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Class
variable {d n : ℕ}

def ordered (f : Fin n → Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.erase i, f i j

def unordered (f : Fin n → Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2), f p.1 p.2

theorem both_orders (f : Fin n → Fin n → ℝ) :
    ordered f = unordered (fun i j => f i j + f j i) := by
  unfold ordered unordered
  have hh := Impl.LaneB.LemStats.sum_ne_eq_sum_lt (fun p : Fin n × Fin n => f p.1 p.2)
  simp only [Prod.fst_swap, Prod.snd_swap] at hh
  dsimp only
  rw [← hh]
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.filter_ne', Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by
    by_cases h : i = j
    · simp [h]
    · simp [h,Ne.symm h]

theorem ordered_add (f g : Fin n → Fin n → ℝ) :
    ordered (fun i j => f i j + g i j) = ordered f + ordered g := by
  simp only [ordered, Finset.sum_add_distrib, mul_add]

theorem unordered_add (f g : Fin n → Fin n → ℝ) :
    unordered (fun i j => f i j + g i j) = unordered f + unordered g := by
  simp only [unordered, Finset.sum_add_distrib, mul_add]

theorem unordered_sub (f g : Fin n → Fin n → ℝ) :
    unordered (fun i j => f i j - g i j) = unordered f - unordered g := by
  simp only [unordered, Finset.sum_sub_distrib, mul_sub]

def triple (f : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ((n : ℝ)^2)⁻¹ * ∑ r ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun r => r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2), f r.1 r.2.1 r.2.2

def diagonal (f : Fin n → Fin n → ℝ) : ℝ :=
  ((n : ℝ)^2)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.erase i, f i j

theorem split_triple (f : Fin n → Fin n → Fin n → ℝ) :
    ((n : ℝ)^2)⁻¹ * (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, f i j k) =
      triple f + diagonal (fun i j => f i j j) := by
  have hL (i j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      ∑ k ∈ Finset.univ.erase i, f i j k =
        (∑ k ∈ (Finset.univ.erase i).erase j, f i j k) + f i j j :=
    (Finset.sum_erase_add _ _ hj).symm
  have he : (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, f i j k) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ((∑ k ∈ (Finset.univ.erase i).erase j, f i j k) + f i j j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hL i)
  rw [he]
  simp only [Finset.sum_add_distrib, mul_add,diagonal]
  congr 1
  unfold triple
  congr 1
  simp only [Finset.sum_filter,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.filter_ne', Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  simp only [h, Ne.symm h, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
  rw [← Finset.filter_ne', Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => by
    by_cases a : i = k
    · subst k; simp
    by_cases b : j = k
    · subst k; simp
    simp [a,b,Ne.symm a,Ne.symm b]

theorem fluct_triple (k : Fin n → Fin n → Pos d) (L : Fin n → Fin n → Pos d →L[ℝ] ℝ) :
    ordered (fun i l => L i l ((n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, k i j)) =
      triple (fun i j l => L i l (k i j)) + diagonal (fun i j => L i j (k i j)) := by
  rw [← split_triple (fun i j l => L i l (k i j))]
  simp only [ordered, map_smul, map_sum,smul_eq_mul, ← Finset.mul_sum, ← mul_assoc,
    sq, mul_inv]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

#print axioms both_orders
#print axioms fluct_triple
