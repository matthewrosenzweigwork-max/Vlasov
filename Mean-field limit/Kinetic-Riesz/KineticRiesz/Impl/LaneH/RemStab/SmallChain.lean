module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Lane H checked helper: rem:stability node RS5, fork step F5d-1 (the smallness chain of one window)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b).
Source: rem:stability l.9859-9868; route PRD-H-R14b (design: Workers/H/notes/RS5_F5d_plan.txt).
One window of the RS5 induction chains: initial phase difference `W0` and external field size `BX` ↦ density bound
`2Q`, `Q = W Kω (W0 + Kdec BX h)` (F3) ↦ gradient bound `2(2Q)/η + M2 η` (Landau) ↦ field difference
`KF (·)^θ K1^{1-θ}` (F5e) ↦ phase bound `W (W0 + h Kdec (κa ΔF + BX))` (F4a).
* `small_chain`: for every `δ > 0` there are `δ0 > 0` and `η > 0` such that `W0, BX ∈ [0, δ0]` make the end bound `≤ δ`.
Pure real analysis; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Filter Topology

/-- F5d-1. The window chain is small when its inputs are small. -/
theorem small_chain {W Kω Kdec h M2 KF K1 κa θ : ℝ} (hθ : 0 < θ) :
    ∀ δ : ℝ, 0 < δ → ∃ δ0 : ℝ, 0 < δ0 ∧ ∃ η : ℝ, 0 < η ∧ ∀ W0 BX : ℝ, |W0| ≤ δ0 → |BX| ≤ δ0 →
      W * (W0 + h * Kdec * (κa * (KF * ((2 * (2 * (W * Kω * (W0 + Kdec * BX * h))) / η + M2 * η) ^ θ *
        K1 ^ (1 - θ))) + BX)) ≤ δ := by
  intro δ hδ
  -- choose `η` with the value at `W0 = BX = 0` below `δ / 2`
  set c := W * (h * Kdec * (κa * KF * K1 ^ (1 - θ))) with hc
  have hg : Continuous (fun η : ℝ => c * (M2 * η) ^ θ) :=
    continuous_const.mul ((continuous_const.mul continuous_id).rpow_const fun _ => Or.inr hθ.le)
  have hg0 : c * (M2 * 0) ^ θ = 0 := by rw [mul_zero, Real.zero_rpow hθ.ne', mul_zero]
  obtain ⟨r, hr, hgr⟩ := Metric.continuous_iff.1 hg 0 (δ / 2) (by linarith)
  set η := r / 2 with hηdef
  have hη : 0 < η := by positivity
  have hgη : c * (M2 * η) ^ θ < δ / 2 := by
    have := hgr η (by rw [Real.dist_eq, sub_zero, abs_of_pos hη]; linarith)
    rw [hg0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  -- continuity of the whole bound in `(W0, BX)` at `0`
  have hu : Continuous (fun p : ℝ × ℝ =>
      (2 * (2 * (W * Kω * (p.1 + Kdec * p.2 * h))) / η + M2 * η) ^ θ) :=
    (by fun_prop : Continuous (fun p : ℝ × ℝ => 2 * (2 * (W * Kω * (p.1 + Kdec * p.2 * h))) / η + M2 * η)).rpow_const
      fun _ => Or.inr hθ.le
  have hF : Continuous (fun p : ℝ × ℝ =>
      W * (p.1 + h * Kdec * (κa * (KF * ((2 * (2 * (W * Kω * (p.1 + Kdec * p.2 * h))) / η + M2 * η) ^ θ *
        K1 ^ (1 - θ))) + p.2))) := by fun_prop
  obtain ⟨r', hr', hFr⟩ := Metric.continuous_iff.1 hF (0, 0) (δ / 2) (by linarith)
  refine ⟨r' / 2, by positivity, η, hη, fun W0 BX hW0 hBX => ?_⟩
  have hd : dist ((W0, BX) : ℝ × ℝ) (0, 0) < r' := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (by linarith) (by linarith)
  have h1 := hFr _ hd
  rw [Real.dist_eq] at h1
  have e : W * ((0 : ℝ) + h * Kdec * (κa * (KF * ((2 * (2 * (W * Kω * ((0 : ℝ) + Kdec * 0 * h))) / η + M2 * η) ^ θ *
      K1 ^ (1 - θ))) + 0)) = c * (M2 * η) ^ θ := by
    rw [hc]; simp only [mul_zero, zero_add, add_zero]; ring_nf
  simp only at h1
  rw [e] at h1
  linarith [le_abs_self (W * (W0 + h * Kdec * (κa * (KF * ((2 * (2 * (W * Kω * (W0 + Kdec * BX * h))) / η + M2 * η) ^ θ *
      K1 ^ (1 - θ))) + BX)) - c * (M2 * η) ^ θ)]

end KineticRiesz.Impl.LaneH.RemStab
