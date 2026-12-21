module
public import KineticRiesz.Pro.MainCThird
public import KineticRiesz.Frozen.LaneB.LemStats

/-! The ordered triple combinatorics and exact correspondence with
the statistic in the fourth clause of lem:stats. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneB.LemStats
variable {N : ℕ}

theorem triple_as_filter (V : Phase d → Phase d → Phase d → ℝ) (Z : Config d N) :
    tripleStatistic V Z = (((N:ℝ)-1)^2)⁻¹ *
      ∑ r ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
        (fun r => r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2), V (Z r.1) (Z r.2.1) (Z r.2.2) := by
  rw [tripleStatistic, inv_pow, Finset.sum_filter, Finset.sum_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun r : Fin N × Fin N × Fin N =>
      if r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2 then V (Z r.1) (Z r.2.1) (Z r.2.2) else 0)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j
  · have e : (Finset.univ.erase i).erase j =
        Finset.univ.filter (fun k => j ≠ k ∧ i ≠ k) := by
      ext k
      simp [ne_comm]
    simp [hij,e,Finset.sum_filter]
  · simp [hij]

theorem triple_swap12 (V : Phase d → Phase d → Phase d → ℝ) (Z : Config d N) :
    tripleStatistic (fun x y z => V y x z) Z = tripleStatistic V Z := by
  unfold tripleStatistic
  congr 1
  refine Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩
  · intro p _
    rfl
  · intro p _
    rfl
  · intro p _
    rw [Finset.erase_right_comm]
    rfl

theorem triple_swap13 (V : Phase d → Phase d → Phase d → ℝ) (Z : Config d N) :
    tripleStatistic (fun x y z => V z y x) Z = tripleStatistic V Z := by
  rw [triple_as_filter,triple_as_filter]
  congr 1
  let σ := fun p : Fin N × Fin N × Fin N => (p.2.2,p.2.1,p.1)
  refine Finset.sum_bij' (fun p _ => σ p) (fun p _ => σ p) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1,h2,h3⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2.symm,h1.symm,h3.symm⟩
  · intro p hp
    obtain ⟨h1,h2,h3⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2.symm,h1.symm,h3.symm⟩
  · intro p _
    rfl
  · intro p _
    rfl
  · intro p _
    rfl

theorem triple_add (V W : Phase d → Phase d → Phase d → ℝ) (Z : Config d N) :
    tripleStatistic (fun x y z => V x y z + W x y z) Z = tripleStatistic V Z + tripleStatistic W Z := by
  simp only [triple_as_filter, Finset.sum_add_distrib,mul_add]

theorem triple_pair (hN : 2 ≤ N) (J : Phase d → Phase d → ℝ) (Z : Config d N) :
    tripleStatistic (fun _ y z => J y z) Z =
      ((N:ℝ)-2) / (N-1) * ustat J Z := by
  rw [← triple_swap13, ← triple_swap12]
  unfold tripleStatistic ustat
  have hc (q : Fin N × Fin N) (hq : q.1 ≠ q.2) :
      ((Finset.univ.erase q.1).erase q.2).card = N - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,Fintype.card_fin]
    omega
  have hcoeff (s : ℝ) : ((N:ℝ)-2) / (N-1) * (((N:ℝ)-1)⁻¹ * s) =
      ((N:ℝ)-1)⁻¹ ^ 2 * (((N:ℝ)-2) * s) := by rw [div_eq_mul_inv]; ring
  rw [hcoeff]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_const,hc q (Finset.mem_filter.mp hq).2,nsmul_eq_mul,Nat.cast_sub hN,Nat.cast_ofNat]

#print axioms triple_as_filter
#print axioms triple_pair
end KineticRiesz.Pro.MainC
