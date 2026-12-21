module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# lem:fieldder node 13 (A2), 2-colour decoupling (l.2285-2288, "Color the `k,n` indices by two colors
as in Lemma lem:stats")

`sum_color_indicator`: `#{c : Fin N → Bool | c k ∧ ¬c n} = 2^N/4` for `k ≠ n`.
`color_decouple`: `Σ_{k≠n ∈ S} T k n = 4·2^{-N} Σ_c Σ_{k∈S, c k} Σ_{n∈S, ¬c n} T k n` in any real module.
Consumer: the A2 colored-sum bound (disjoint classes `I₁ = S ∩ c⁻¹ true`, `I₂ = S ∩ c⁻¹ false`).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

/-- Number of 2-colourings with `c k = true`, `c n = false` (`k ≠ n`), as a real: `2^N / 4`. -/
theorem sum_color_indicator {N : ℕ} {k n : Fin N} (hkn : k ≠ n) :
    ∑ c : Fin N → Bool, (if c k = true ∧ c n = false then (1 : ℝ) else 0) = 2 ^ N / 4 := by
  classical
  set h : Fin N → Bool → ℝ := fun l b =>
    if l = k then (if b then 1 else 0) else if l = n then (if b then 0 else 1) else 1 with hh
  have e1 : ∀ c : Fin N → Bool, (if c k = true ∧ c n = false then (1 : ℝ) else 0) =
      ∏ l, h l (c l) := by
    intro c
    by_cases hc : c k = true ∧ c n = false
    · rw [if_pos hc]
      refine (Finset.prod_eq_one fun l _ => ?_).symm
      simp only [hh]
      by_cases hlk : l = k
      · subst hlk; simp [hc.1]
      · by_cases hln : l = n
        · subst hln; simp [hlk, hc.2]
        · simp [hlk, hln]
    · rw [if_neg hc]
      symm
      rcases not_and_or.1 hc with h1 | h1
      · refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp only [hh, if_true]
        simp at h1; simp [h1]
      · refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
        simp only [hh, if_neg (Ne.symm hkn), if_true]
        simp at h1; simp [h1]
  have e2 : ∀ l : Fin N, ∑ b : Bool, h l b = if l = k ∨ l = n then 1 else 2 := by
    intro l
    simp only [hh, Fintype.sum_bool]
    by_cases hlk : l = k
    · simp [hlk]
    · by_cases hln : l = n
      · subst hln; simp [Ne.symm hkn]
      · simp [hlk, hln]; norm_num
  rw [Finset.sum_congr rfl fun c _ => e1 c, ← Fintype.prod_sum h]
  rw [Finset.prod_congr rfl fun l _ => e2 l, Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const]
  have hcard : (Finset.univ.filter (fun l : Fin N => ¬(l = k ∨ l = n))).card = N - 2 := by
    have : Finset.univ.filter (fun l : Fin N => ¬(l = k ∨ l = n)) =
        (Finset.univ.erase k).erase n := by
      ext l; simp [Finset.mem_erase, not_or, and_comm]
    rw [this, Finset.card_erase_of_mem (by simp [Ne.symm hkn]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hcard]
  have hN : 2 ≤ N := by
    have := Fintype.card_le_of_injective (fun b : Bool => if b then k else n) (by
      intro a b hab; cases a <;> cases b <;> simp_all [Ne.symm hkn])
    simpa using this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 2 + m - 2 = m by omega, pow_add]; ring

/-- **2-colour decoupling** (as in lem:stats, l.2285-2288): the off-diagonal sum is `4·2^{-N}`
times the sum over all colourings of the cross sums. -/
theorem color_decouple {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Finset (Fin N))
    (T : Fin N → Fin N → V) :
    ∑ k ∈ S, ∑ n ∈ S.filter (· ≠ k), T k n = (4 / 2 ^ N : ℝ) • ∑ c : Fin N → Bool,
      ∑ k ∈ S.filter (fun k => c k = true), ∑ n ∈ S.filter (fun n => c n = false), T k n := by
  classical
  have e : ∀ c : Fin N → Bool, ∑ k ∈ S.filter (fun k => c k = true),
      ∑ n ∈ S.filter (fun n => c n = false), T k n = ∑ k ∈ S, ∑ n ∈ S,
        (if c k = true ∧ c n = false then (1 : ℝ) else 0) • T k n := by
    intro c
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_filter]
    by_cases hk : c k = true
    · simp only [hk, if_true, true_and]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    · simp [hk]
  simp_rw [e]
  have hswap : ∑ c : Fin N → Bool, ∑ k ∈ S, ∑ n ∈ S,
      (if c k = true ∧ c n = false then (1 : ℝ) else 0) • T k n =
      ∑ k ∈ S, ∑ n ∈ S, ∑ c : Fin N → Bool,
      (if c k = true ∧ c n = false then (1 : ℝ) else 0) • T k n := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hswap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_smul, smul_smul]
  by_cases hnk : n = k
  · subst hnk
    simp
  · rw [if_pos hnk, sum_color_indicator (Ne.symm hnk)]
    have : (4 / 2 ^ N : ℝ) * (2 ^ N / 4) = 1 := by field_simp
    rw [this, one_smul]

end KineticRiesz.Impl.LaneC.LemFieldderAux
