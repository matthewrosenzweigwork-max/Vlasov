module

public import KineticRiesz.Impl.LaneD.L4Mol
public import Mathlib.Topology.Order.Lattice

/-! # Lane H checked helper: rem:stability node RS5, fork step F6a/F6c (continuity exit and closeness of the low norms)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14a/R14b).
Source: rem:stability l.9858-9882 ("the remark excludes such an exit"); route PRD-H-R14a/R14b (design: Workers/H/notes/RS5_F6_plan.txt).
* `exit_cont1`, `exit_cont`: the continuity argument at the exit time. If `φ_m` (`m = 1, 2, 3`) are continuous on `[0, B]`, start
  below `M`, and the bound `≤ M` on any `[0, τ]` improves to `≤ M' < M` there, then `φ_m ≤ M` on all of `[0, B]`.
* `wq_le_add`: if `D^m ρ1 - D^m ρ2` has sup norm `≤ ε` and vanishes off the ball of radius `R`, then
  `wq N m ρ1 ≤ wq N m ρ2 + d^m (1 + R)^N ε` (lane D's `L4Mol.wq`).
Pure analysis; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set Filter Topology
open KineticRiesz KineticRiesz.Impl.LaneD.L4Mol KineticRiesz.Impl.LaneD.CoordExp

/-- F6a-1. The continuity exit for one function. -/
theorem exit_cont1 {ψ : ℝ → ℝ} {B M M' : ℝ} (hM : M' < M) (hc : ContinuousOn ψ (Icc 0 B)) (h0 : ψ 0 < M)
    (himp : ∀ τ ∈ Icc 0 B, (∀ u ∈ Icc 0 τ, ψ u ≤ M) → ∀ u ∈ Icc 0 τ, ψ u ≤ M') :
    ∀ u ∈ Icc 0 B, ψ u ≤ M := by
  by_contra hne
  simp only [not_forall, not_le] at hne
  obtain ⟨u, hu, hMu⟩ := hne
  set K := Icc 0 B ∩ ψ ⁻¹' Ici M with hKdef
  have hKc : IsClosed K := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hKne : K.Nonempty := ⟨u, hu, hMu.le⟩
  have hKb : BddBelow K := ⟨0, fun x hx => hx.1.1⟩
  have hu1 : sInf K ∈ K := hKc.csInf_mem hKne hKb
  set u1 := sInf K with hu1def
  have hlt : ∀ x ∈ Icc 0 B, x < u1 → ψ x < M := fun x hx hxl => by
    by_contra h
    exact absurd (csInf_le hKb ⟨hx, not_lt.1 h⟩) (not_le.2 hxl)
  have hpos : 0 < u1 := by
    rcases eq_or_lt_of_le hu1.1.1 with h | h
    · have := hu1.2
      rw [← h] at this
      exact absurd (mem_Ici.1 this) (not_le.2 h0)
    · exact h
  have hsub : Ico 0 u1 ⊆ Icc 0 B := fun x hx => ⟨hx.1, hx.2.le.trans hu1.1.2⟩
  have hcl : u1 ∈ closure (Ico 0 u1) := by
    rw [closure_Ico hpos.ne]; exact ⟨hpos.le, le_rfl⟩
  have hmem := ((hc u1 hu1.1).mono hsub).mem_closure_image hcl
  have hu1M : ψ u1 ≤ M := by
    have : closure (ψ '' Ico 0 u1) ⊆ Iic M :=
      closure_minimal (fun y ⟨x, hx, hy⟩ => hy ▸ (hlt x (hsub hx) hx.2).le) isClosed_Iic
    exact this hmem
  have hle : ∀ x ∈ Icc 0 u1, ψ x ≤ M := fun x hx => by
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h]; exact hu1M
    · exact (hlt x ⟨hx.1, hx.2.trans hu1.1.2⟩ h).le
  have := himp u1 hu1.1 hle u1 ⟨hpos.le, le_rfl⟩
  exact absurd (mem_Ici.1 hu1.2) (not_le.2 (this.trans_lt hM))

/-- F6a. The continuity exit for the three low norms. -/
theorem exit_cont {φ : ℕ → ℝ → ℝ} {B M M' : ℝ} (hM : M' < M)
    (hc : ∀ m, 1 ≤ m → m ≤ 3 → ContinuousOn (φ m) (Icc 0 B))
    (h0 : ∀ m, 1 ≤ m → m ≤ 3 → φ m 0 < M)
    (himp : ∀ τ ∈ Icc 0 B, (∀ u ∈ Icc 0 τ, ∀ m, 1 ≤ m → m ≤ 3 → φ m u ≤ M) →
      ∀ u ∈ Icc 0 τ, ∀ m, 1 ≤ m → m ≤ 3 → φ m u ≤ M') :
    ∀ u ∈ Icc 0 B, ∀ m, 1 ≤ m → m ≤ 3 → φ m u ≤ M := by
  set ψ : ℝ → ℝ := fun u => max (φ 1 u) (max (φ 2 u) (φ 3 u)) with hψ
  have hiff : ∀ u c, ψ u ≤ c ↔ ∀ m, 1 ≤ m → m ≤ 3 → φ m u ≤ c := fun u c => by
    simp only [hψ, max_le_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩ m hm1 hm3
      interval_cases m
      · exact h1
      · exact h2
      · exact h3
    · intro h
      exact ⟨h 1 le_rfl (by norm_num), h 2 (by norm_num) (by norm_num), h 3 (by norm_num) le_rfl⟩
  have hψc : ContinuousOn ψ (Icc 0 B) :=
    ContinuousOn.sup (hc 1 le_rfl (by norm_num))
      (ContinuousOn.sup (hc 2 (by norm_num) (by norm_num)) (hc 3 (by norm_num) le_rfl))
  have hψ0 : ψ 0 < M := by
    simp only [hψ, max_lt_iff]
    exact ⟨h0 1 le_rfl (by norm_num), h0 2 (by norm_num) (by norm_num), h0 3 (by norm_num) le_rfl⟩
  have h := exit_cont1 hM hψc hψ0 fun τ hτ hb u hu =>
    (hiff u M').2 (himp τ hτ (fun u' hu' => (hiff u' M).1 (hb u' hu')) u hu)
  exact fun u hu => (hiff u M).1 (h u hu)

variable {d : ℕ}

/-- F6c. Closeness of the low norms: `wq N m ρ1 ≤ wq N m ρ2 + d^m (1 + R)^N ε`. -/
theorem wq_le_add {N R ε C : ℝ} {m : ℕ} (hN : 0 ≤ N) (hR0 : 0 ≤ R) {ρ1 ρ2 : Pos d → ℝ}
    (hdec : ∀ (I : Fin m → Fin d) x, |iteratedFDeriv ℝ m ρ2 x (fun j => eb d (I j))| ≤ C * (1 + ‖x‖) ^ (-N))
    (hε : ∀ x, ‖iteratedFDeriv ℝ m ρ1 x - iteratedFDeriv ℝ m ρ2 x‖ ≤ ε)
    (hR : ∀ x, R < ‖x‖ → iteratedFDeriv ℝ m ρ1 x = iteratedFDeriv ℝ m ρ2 x) :
    wq N m ρ1 ≤ wq N m ρ2 + (d : ℝ) ^ m * ((1 + R) ^ N * ε) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
  unfold wq
  rw [← sum_const_coord, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun I _ => ciSup_le fun x => ?_
  have h2 := le_ciSup (bddAbove_weighted (hdec I)) x
  have hw : 0 ≤ (1 + ‖x‖) ^ N := by positivity
  have hsplit : |iteratedFDeriv ℝ m ρ1 x (fun j => eb d (I j))| ≤
      |iteratedFDeriv ℝ m ρ2 x (fun j => eb d (I j))| +
        |(iteratedFDeriv ℝ m ρ1 x - iteratedFDeriv ℝ m ρ2 x) (fun j => eb d (I j))| := by
    rw [sub_apply]
    have := abs_sub_abs_le_abs_sub (iteratedFDeriv ℝ m ρ1 x (fun j => eb d (I j)))
      (iteratedFDeriv ℝ m ρ2 x (fun j => eb d (I j)))
    linarith
  have hdiff : (1 + ‖x‖) ^ N * |(iteratedFDeriv ℝ m ρ1 x - iteratedFDeriv ℝ m ρ2 x) (fun j => eb d (I j))| ≤
      (1 + R) ^ N * ε := by
    by_cases hx : ‖x‖ ≤ R
    · refine mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith) hN)
        ((abs_apply_eb_le m _ I).trans (hε x)) (abs_nonneg _) (by positivity)
    · rw [hR x (not_le.1 hx), sub_self, zero_apply, abs_zero, mul_zero]
      positivity
  calc (1 + ‖x‖) ^ N * |iteratedFDeriv ℝ m ρ1 x (fun j => eb d (I j))|
      ≤ (1 + ‖x‖) ^ N * |iteratedFDeriv ℝ m ρ2 x (fun j => eb d (I j))| +
        (1 + ‖x‖) ^ N * |(iteratedFDeriv ℝ m ρ1 x - iteratedFDeriv ℝ m ρ2 x) (fun j => eb d (I j))| := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsplit hw
    _ ≤ _ := add_le_add h2 hdiff

end KineticRiesz.Impl.LaneH.RemStab
