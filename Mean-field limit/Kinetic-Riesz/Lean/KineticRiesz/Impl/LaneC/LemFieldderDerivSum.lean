module

public import KineticRiesz.Frozen.LaneC.Sec2.VDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# lem:fieldder, the field-weighted derivative sum (l.2253-2259)

"For clarity, the part of the derivative multiplied by the fields is exactly
`Σ_l (∂_{v_l} P_i) Δ_l = (N-1)^{-2} Σ_{k≠i,j} Σ_{l∈{i,k}} Σ_{n≠l} (∂_{v_l} P_{ik}) L_t(z_l,z_n)`."

Generic calculus form: for `P_i(Z) = c Σ_{k∈S} P(z_i, z_k)` with `S = {k ≠ i, j}`,
`Σ_l (∂_{v_l} P_i) Δ_l = c Σ_{k∈S} (∂₁P(z_i,z_k) Δ_i + ∂₂P(z_i,z_k) Δ_k)`, wherever every
summand is differentiable in the moving velocity. Consumers: steps A1-A3 of lem:fieldder.
-/

set_option autoImplicit false

public section

open Set Filter Topology
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- `∂_{v_l}` of `c Σ_{k∈S} P(z_i, z_k)`, by cases on `l`. -/
theorem vDeriv_sum_pair {N : ℕ} (P : Phase d → Phase d → Pos d) (c : ℝ) (i j : Fin N)
    (Z : Config d N) (l : Fin N)
    (hD₁ : l = i → ∀ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
      DifferentiableAt ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2)
    (hD₂ : l ≠ i → l ≠ j → DifferentiableAt ℝ (fun v => P (Z i) ((Z l).1, v)) (Z l).2) :
    vDeriv (fun Z' : Config d N =>
        c • ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), P (Z' i) (Z' k)) Z l =
      if l = i then c • ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
          fderiv ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2
      else if l ≠ j then c • fderiv ℝ (fun v => P (Z i) ((Z l).1, v)) (Z l).2 else 0 := by
  classical
  set S := Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) with hS
  unfold vDeriv
  by_cases hli : l = i
  · subst hli
    rw [if_pos rfl]
    have e : (fun v : Pos d => c • ∑ k ∈ S, P (Function.update Z l ((Z l).1, v) l)
        (Function.update Z l ((Z l).1, v) k)) = fun v => c • ∑ k ∈ S, P ((Z l).1, v) (Z k) := by
      funext v
      congr 1
      refine Finset.sum_congr (by simp) fun k hk => ?_
      have hk' : k ≠ l := (Finset.mem_filter.1 hk).2.1
      rw [Function.update_self, Function.update_of_ne hk']
    rw [e, fderiv_fun_const_smul (DifferentiableAt.fun_sum fun k hk => hD₁ rfl k hk),
      fderiv_fun_sum fun k hk => hD₁ rfl k hk]
  · rw [if_neg hli]
    by_cases hlj : l ≠ j
    · rw [if_pos hlj]
      have hlS : l ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hli, hlj⟩
      have e : (fun v : Pos d => c • ∑ k ∈ S, P (Function.update Z l ((Z l).1, v) i)
          (Function.update Z l ((Z l).1, v) k)) = fun v => c • (P (Z i) ((Z l).1, v) +
            ∑ k ∈ S.erase l, P (Z i) (Z k)) := by
        funext v
        rw [Function.update_of_ne (Ne.symm hli), ← Finset.add_sum_erase S _ hlS,
          Function.update_self]
        congr 2
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [e, fderiv_fun_const_smul ((hD₂ hli hlj).add_const _), fderiv_add_const]
    · rw [if_neg hlj]
      have hlj' : l = j := not_not.1 hlj
      subst hlj'
      have e : (fun v : Pos d => c • ∑ k ∈ S, P (Function.update Z l ((Z l).1, v) i)
          (Function.update Z l ((Z l).1, v) k)) = fun _ => c • ∑ k ∈ S, P (Z i) (Z k) := by
        funext v
        rw [Function.update_of_ne (Ne.symm hli)]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (Finset.mem_filter.1 hk).2.2]
      rw [e]
      exact fderiv_const_apply _

/-- The field-weighted derivative sum (l.2253-2259), generic form. -/
theorem sum_vDeriv_pair {N : ℕ} (P : Phase d → Phase d → Pos d) (c : ℝ) {i j : Fin N}
    (hij : i ≠ j) (Z : Config d N) (Δ : Fin N → Pos d)
    (hD₁ : ∀ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
      DifferentiableAt ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2)
    (hD₂ : ∀ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
      DifferentiableAt ℝ (fun v => P (Z i) ((Z k).1, v)) (Z k).2) :
    ∑ l : Fin N, vDeriv (fun Z' : Config d N =>
        c • ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), P (Z' i) (Z' k)) Z l (Δ l) =
      c • ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j),
        (fderiv ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2 (Δ i) +
          fderiv ℝ (fun v => P (Z i) ((Z k).1, v)) (Z k).2 (Δ k)) := by
  classical
  set S := Finset.univ.filter (fun k : Fin N => k ≠ i ∧ k ≠ j) with hS
  have hv : ∀ l, vDeriv (fun Z' : Config d N => c • ∑ k ∈ S, P (Z' i) (Z' k)) Z l =
      if l = i then c • ∑ k ∈ S, fderiv ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2
      else if l ≠ j then c • fderiv ℝ (fun v => P (Z i) ((Z l).1, v)) (Z l).2 else 0 :=
    fun l => vDeriv_sum_pair P c i j Z l (fun _ => hD₁) fun hli hlj =>
      hD₂ l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hli, hlj⟩)
  simp only [hv]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [if_pos rfl]
  have h2 : ∑ l ∈ Finset.univ.erase i, (if l = i then
        c • ∑ k ∈ S, fderiv ℝ (fun v => P ((Z i).1, v) (Z k)) (Z i).2
      else if l ≠ j then c • fderiv ℝ (fun v => P (Z i) ((Z l).1, v)) (Z l).2 else 0) (Δ l) =
      ∑ l ∈ S, c • fderiv ℝ (fun v => P (Z i) ((Z l).1, v)) (Z l).2 (Δ l) := by
    rw [← Finset.sum_subset (s₁ := S) (s₂ := Finset.univ.erase i)
      (fun l hl => Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hl).2.1, Finset.mem_univ _⟩)]
    · refine Finset.sum_congr rfl fun l hl => ?_
      obtain ⟨-, hli, hlj⟩ := Finset.mem_filter.1 hl
      simp [hli, hlj]
    · intro l hl hlS
      have hli : l ≠ i := Finset.ne_of_mem_erase hl
      have hlj : l = j := by
        by_contra h
        exact hlS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hli, h⟩)
      simp [hlj, hij.symm]
  rw [h2]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, Finset.smul_sum,
    Finset.sum_add_distrib, smul_add]

end KineticRiesz.Impl.LaneC.LemFieldderAux
