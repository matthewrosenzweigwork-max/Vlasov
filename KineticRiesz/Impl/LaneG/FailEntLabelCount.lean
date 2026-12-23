module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

/-!
# th:failure (iv), node Fiv5a / Fiv4: the repeated-group label counts (lane F)

Source: sec:jointentropy l.6474-6497 ("condition further on the `k` sampled labels being from
different groups"; the other label choices have weight `O_k(1/N)`) and sec:logpair l.6499-6502
("the probability of sampling two different complete pairs among `k` labels is `O_k(N^{-2})`").

The permuted law samples labels by a uniform permutation `σ` of `Fin N`; particle `i` lies in group
`g i`, and every group has at most `m` members (`hfib`).  Counting permutations:

* `card_filter_samegrp_swap`: right multiplication by `swap b c` moves the condition
  `g (σ a) = g (σ b)` to `g (σ a) = g (σ c)`;
* `card_filter_samegrp_mul_le` (core double count): with any side condition `R` that is invariant
  under these swaps, `#{R ∧ g(σ a) = g(σ b)} · (N - 1 - |S|) ≤ (m - 1) · #{R}`;
* `card_samegrp_mul_le`: one fixed pair of labels, `#{g(σ a) = g(σ b)} · (N - 1) ≤ (m - 1) N!`;
* `card_repeated_mul_le`: some two of the first `k` labels share a group,
  `# · (N - 1) ≤ k² (m - 1) N!` (weight `O_k(1/N)`);
* `card_twoPairs_mul_le`, `card_twoPairs_labels_mul_le`: two disjoint label pairs, each inside one
  group, `# · ((N - 3)(N - 1)) ≤ (m - 1)² N!` per choice and `≤ k⁴ (m - 1)² N!` over the first `k`
  labels (weight `O_k(1/N²)`);
* `card_fiber_finProdFinEquiv`: the groups of `Fin (m * n)` (second component of
  `finProdFinEquiv.symm`, as in the frozen `grpConfig`) have exactly `m` members.

UNCONDITIONAL; Mathlib only.  Proof-internal helpers for th:failure (Fiv4, Fiv5a/5h, Fiv6).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Finset Equiv

variable {N : ℕ} {β : Type*} [DecidableEq β]

/-- A label `c ≠ a` (outside `C ∌ a`) in the group of `σ a`: at most `m - 1` choices. -/
theorem card_filter_samegrp_le (g : Fin N → β) (m : ℕ)
    (hfib : ∀ x, (univ.filter fun y => g y = g x).card ≤ m) (σ : Perm (Fin N)) (a : Fin N)
    (C : Finset (Fin N)) (hC : a ∉ C) :
    (C.filter fun c => g (σ a) = g (σ c)).card ≤ m - 1 := by
  have h1 : (C.filter fun c => g (σ a) = g (σ c)).card ≤
      ((univ.filter fun y => g y = g (σ a)).erase (σ a)).card := by
    refine card_le_card_of_injOn σ (fun c hc => ?_) σ.injective.injOn
    have hc' := mem_filter.1 (mem_coe.1 hc)
    refine mem_coe.2 (mem_erase.2 ⟨fun h => hC ?_, mem_filter.2 ⟨mem_univ _, hc'.2.symm⟩⟩)
    rw [← σ.injective h]
    exact hc'.1
  have hmem : σ a ∈ univ.filter fun y => g y = g (σ a) := mem_filter.2 ⟨mem_univ _, rfl⟩
  rw [card_erase_of_mem hmem] at h1
  exact h1.trans (Nat.sub_le_sub_right (hfib _) 1)

/-- Right multiplication by `swap b c` (with `a ∉ {b, c}`) exchanges the conditions
`g (σ a) = g (σ c)` and `g (σ a) = g (σ b)`, for a swap-invariant side condition `R`. -/
theorem card_filter_samegrp_swap (g : Fin N → β) (R : Perm (Fin N) → Prop) [DecidablePred R]
    (a b c : Fin N) (hab : a ≠ b) (hca : c ≠ a) (hR : ∀ σ, R (σ * swap b c) ↔ R σ) :
    (univ.filter fun σ : Perm (Fin N) => R σ ∧ g (σ a) = g (σ c)).card =
      (univ.filter fun σ : Perm (Fin N) => R σ ∧ g (σ a) = g (σ b)).card := by
  refine card_equiv (Equiv.mulRight (swap b c)) fun σ => ?_
  have h1 : (σ * swap b c) a = σ a := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hab hca.symm]
  have h2 : (σ * swap b c) b = σ c := by
    rw [Perm.mul_apply, swap_apply_left]
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight, h1, h2, hR]

/-- Core double count.  `R` is a side condition invariant under right multiplication by
`swap b c` for every `c ∉ S`, `c ≠ a`. -/
theorem card_filter_samegrp_mul_le (g : Fin N → β) (m : ℕ)
    (hfib : ∀ x, (univ.filter fun y => g y = g x).card ≤ m)
    (R : Perm (Fin N) → Prop) [DecidablePred R] (S : Finset (Fin N)) (a b : Fin N)
    (ha : a ∉ S) (hab : a ≠ b)
    (hR : ∀ σ c, c ∉ S → c ≠ a → (R (σ * swap b c) ↔ R σ)) :
    (univ.filter fun σ : Perm (Fin N) => R σ ∧ g (σ a) = g (σ b)).card * (N - 1 - S.card) ≤
      (m - 1) * (univ.filter R).card := by
  set C : Finset (Fin N) := (univ \ S).erase a with hCdef
  have hC : C.card = N - 1 - S.card := by
    rw [hCdef, card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, ha⟩),
      card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, Nat.sub_right_comm]
  have haC : a ∉ C := by rw [hCdef]; exact notMem_erase a _
  have hsw : ∀ c ∈ C,
      (univ.filter fun σ : Perm (Fin N) => R σ ∧ g (σ a) = g (σ c)).card =
        (univ.filter fun σ : Perm (Fin N) => R σ ∧ g (σ a) = g (σ b)).card := by
    intro c hc
    have hc' := mem_erase.1 hc
    exact card_filter_samegrp_swap g R a b c hab hc'.1
      (fun σ => hR σ c (mem_sdiff.1 hc'.2).2 hc'.1)
  calc (univ.filter fun σ : Perm (Fin N) => R σ ∧ g (σ a) = g (σ b)).card * (N - 1 - S.card)
      = ∑ c ∈ C, (univ.filter fun σ : Perm (Fin N) => R σ ∧ g (σ a) = g (σ c)).card := by
        rw [sum_congr rfl hsw, sum_const, smul_eq_mul, hC, mul_comm]
    _ = ∑ c ∈ C, ∑ σ : Perm (Fin N), if R σ ∧ g (σ a) = g (σ c) then 1 else 0 := by
        simp only [card_filter]
    _ = ∑ σ : Perm (Fin N), ∑ c ∈ C, if R σ ∧ g (σ a) = g (σ c) then 1 else 0 := sum_comm
    _ ≤ ∑ σ : Perm (Fin N), if R σ then m - 1 else 0 := by
        refine sum_le_sum fun σ _ => ?_
        by_cases hσ : R σ
        · simp only [hσ, true_and, ite_true]
          rw [← card_filter]
          exact card_filter_samegrp_le g m hfib σ a C haC
        · simp [hσ]
    _ = (m - 1) * (univ.filter R).card := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

/-- One fixed pair of labels in one group: weight `≤ (m - 1)/(N - 1)`. -/
theorem card_samegrp_mul_le (g : Fin N → β) (m : ℕ)
    (hfib : ∀ x, (univ.filter fun y => g y = g x).card ≤ m) (a b : Fin N) (hab : a ≠ b) :
    (univ.filter fun σ : Perm (Fin N) => g (σ a) = g (σ b)).card * (N - 1) ≤
      (m - 1) * N.factorial := by
  have h := card_filter_samegrp_mul_le g m hfib (fun _ => True) ∅ a b (notMem_empty a) hab
    (fun _ _ _ _ => Iff.rfl)
  simp only [true_and, card_empty, Nat.sub_zero, filter_true, card_univ, Fintype.card_perm,
    Fintype.card_fin] at h
  exact h

/-- Some two of the first `k` labels share a group: weight `≤ k² (m - 1)/(N - 1)`. -/
theorem card_repeated_mul_le (g : Fin N → β) (m : ℕ)
    (hfib : ∀ x, (univ.filter fun y => g y = g x).card ≤ m) (k : ℕ) (hk : k ≤ N) :
    (univ.filter fun σ : Perm (Fin N) =>
        ∃ a b : Fin k, a ≠ b ∧ g (σ (Fin.castLE hk a)) = g (σ (Fin.castLE hk b))).card * (N - 1) ≤
      k * k * (m - 1) * N.factorial := by
  classical
  set P : Finset (Fin k × Fin k) := univ.filter fun p => p.1 ≠ p.2 with hP
  have hsub : (univ.filter fun σ : Perm (Fin N) =>
        ∃ a b : Fin k, a ≠ b ∧ g (σ (Fin.castLE hk a)) = g (σ (Fin.castLE hk b))) ⊆
      P.biUnion fun p => univ.filter fun σ : Perm (Fin N) =>
        g (σ (Fin.castLE hk p.1)) = g (σ (Fin.castLE hk p.2)) := by
    intro σ hσ
    obtain ⟨a, b, hab, he⟩ := (mem_filter.1 hσ).2
    exact mem_biUnion.2 ⟨(a, b), mem_filter.2 ⟨mem_univ _, hab⟩, mem_filter.2 ⟨mem_univ _, he⟩⟩
  have hPc : P.card ≤ k * k := by
    refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
  calc _ ≤ (∑ p ∈ P, (univ.filter fun σ : Perm (Fin N) =>
          g (σ (Fin.castLE hk p.1)) = g (σ (Fin.castLE hk p.2))).card) * (N - 1) :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ p ∈ P, (univ.filter fun σ : Perm (Fin N) =>
          g (σ (Fin.castLE hk p.1)) = g (σ (Fin.castLE hk p.2))).card * (N - 1) := sum_mul _ _ _
    _ ≤ ∑ _p ∈ P, (m - 1) * N.factorial := by
        refine sum_le_sum fun p hp => card_samegrp_mul_le g m hfib _ _ ?_
        exact fun h => (mem_filter.1 hp).2 (Fin.castLE_injective hk h)
    _ = P.card * ((m - 1) * N.factorial) := by rw [sum_const, smul_eq_mul]
    _ ≤ k * k * ((m - 1) * N.factorial) := Nat.mul_le_mul_right _ hPc
    _ = k * k * (m - 1) * N.factorial := by ring

/-- Two disjoint fixed label pairs, each inside one group: weight `≤ (m - 1)²/((N - 1)(N - 3))`. -/
theorem card_twoPairs_mul_le (g : Fin N → β) (m : ℕ)
    (hfib : ∀ x, (univ.filter fun y => g y = g x).card ≤ m) (a b c e : Fin N)
    (hab : a ≠ b) (hce : c ≠ e) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) :
    (univ.filter fun σ : Perm (Fin N) => g (σ c) = g (σ e) ∧ g (σ a) = g (σ b)).card *
        ((N - 3) * (N - 1)) ≤ (m - 1) * (m - 1) * N.factorial := by
  have hS : ({c, e} : Finset (Fin N)).card = 2 := card_pair hce
  have haS : a ∉ ({c, e} : Finset (Fin N)) := by simp [hac, hae]
  have hR : ∀ (σ : Perm (Fin N)) (c' : Fin N), c' ∉ ({c, e} : Finset (Fin N)) → c' ≠ a →
      (g ((σ * swap b c') c) = g ((σ * swap b c') e) ↔ g (σ c) = g (σ e)) := by
    intro σ c' hc' _
    have hc1 : c ≠ c' := fun h => hc' (by simp [h])
    have he1 : e ≠ c' := fun h => hc' (by simp [h])
    rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm hbc) hc1,
      swap_apply_of_ne_of_ne (Ne.symm hbe) he1]
  have h1 := card_filter_samegrp_mul_le g m hfib (fun σ => g (σ c) = g (σ e)) {c, e} a b haS hab hR
  have h2 := card_samegrp_mul_le g m hfib c e hce
  rw [hS, show N - 1 - 2 = N - 3 by omega] at h1
  calc _ = (univ.filter fun σ : Perm (Fin N) => g (σ c) = g (σ e) ∧ g (σ a) = g (σ b)).card *
          (N - 3) * (N - 1) := by ring
    _ ≤ (m - 1) * (univ.filter fun σ : Perm (Fin N) => g (σ c) = g (σ e)).card * (N - 1) :=
        Nat.mul_le_mul_right _ h1
    _ = (m - 1) * ((univ.filter fun σ : Perm (Fin N) => g (σ c) = g (σ e)).card * (N - 1)) := by
        ring
    _ ≤ (m - 1) * ((m - 1) * N.factorial) := Nat.mul_le_mul_left _ h2
    _ = (m - 1) * (m - 1) * N.factorial := by ring

/-- Two disjoint pairs among the first `k` labels, each inside one group (in particular, two
different complete groups among the sampled labels): weight `≤ k⁴ (m - 1)²/((N - 1)(N - 3))`. -/
theorem card_twoPairs_labels_mul_le (g : Fin N → β) (m : ℕ)
    (hfib : ∀ x, (univ.filter fun y => g y = g x).card ≤ m) (k : ℕ) (hk : k ≤ N) :
    (univ.filter fun σ : Perm (Fin N) => ∃ a b c e : Fin k,
        a ≠ b ∧ c ≠ e ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧
        g (σ (Fin.castLE hk c)) = g (σ (Fin.castLE hk e)) ∧
        g (σ (Fin.castLE hk a)) = g (σ (Fin.castLE hk b))).card * ((N - 3) * (N - 1)) ≤
      k * k * k * k * ((m - 1) * (m - 1)) * N.factorial := by
  classical
  set ι : Fin k → Fin N := Fin.castLE hk with hι
  have hinj : Function.Injective ι := Fin.castLE_injective hk
  set P : Finset ((Fin k × Fin k) × (Fin k × Fin k)) := univ.filter fun p =>
    p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2 ∧ p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧
      p.1.2 ≠ p.2.2 with hP
  set T : (Fin k × Fin k) × (Fin k × Fin k) → Finset (Perm (Fin N)) := fun p =>
    univ.filter fun σ : Perm (Fin N) =>
      g (σ (ι p.2.1)) = g (σ (ι p.2.2)) ∧ g (σ (ι p.1.1)) = g (σ (ι p.1.2)) with hT
  have hsub : (univ.filter fun σ : Perm (Fin N) => ∃ a b c e : Fin k,
        a ≠ b ∧ c ≠ e ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧
        g (σ (ι c)) = g (σ (ι e)) ∧ g (σ (ι a)) = g (σ (ι b))) ⊆ P.biUnion T := by
    intro σ hσ
    obtain ⟨a, b, c, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_filter.1 hσ).2
    exact mem_biUnion.2 ⟨((a, b), (c, e)), mem_filter.2 ⟨mem_univ _, h1, h2, h3, h4, h5, h6⟩,
      mem_filter.2 ⟨mem_univ _, h7, h8⟩⟩
  have hPc : P.card ≤ k * k * k * k := by
    refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact le_of_eq (by ring)
  calc _ ≤ (∑ p ∈ P, (T p).card) * ((N - 3) * (N - 1)) :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ p ∈ P, (T p).card * ((N - 3) * (N - 1)) := sum_mul _ _ _
    _ ≤ ∑ _p ∈ P, (m - 1) * (m - 1) * N.factorial := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := mem_filter.1 hp
        exact card_twoPairs_mul_le g m hfib _ _ _ _ (fun h => h1 (hinj h))
          (fun h => h2 (hinj h)) (fun h => h3 (hinj h)) (fun h => h4 (hinj h))
          (fun h => h5 (hinj h)) (fun h => h6 (hinj h))
    _ = P.card * ((m - 1) * (m - 1) * N.factorial) := by rw [sum_const, smul_eq_mul]
    _ ≤ k * k * k * k * ((m - 1) * (m - 1) * N.factorial) := Nat.mul_le_mul_right _ hPc
    _ = k * k * k * k * ((m - 1) * (m - 1)) * N.factorial := by ring

/-- The groups of `Fin (m * n)` (second component of `finProdFinEquiv.symm`) have `m` members. -/
theorem card_fiber_finProdFinEquiv (m n : ℕ) (x : Fin (m * n)) :
    (univ.filter fun y : Fin (m * n) =>
        (finProdFinEquiv.symm y).2 = (finProdFinEquiv.symm x).2).card = m := by
  set i := (finProdFinEquiv.symm x).2
  have h : (univ.filter fun y : Fin (m * n) => (finProdFinEquiv.symm y).2 = i).card =
      (univ.filter fun p : Fin m × Fin n => p.2 = i).card :=
    card_equiv finProdFinEquiv.symm fun y => by simp
  rw [h]
  have h2 : (univ.filter fun p : Fin m × Fin n => p.2 = i) = (univ : Finset (Fin m)) ×ˢ {i} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
  rw [h2, card_product, card_univ, Fintype.card_fin, card_singleton, mul_one]

end KineticRiesz.Impl.LaneG.FailEnt
