module

public import Mathlib.Analysis.ODE.Gronwall

/-! # Lane H checked helper: rem:stability node RS1 (Gronwall for characteristics)
Author: worker-H (Claude Opus 5.5), 2026-12-14. Consumer: RS8 (clause 3 of `rem_stability_cutoff`), source l.9875-9880.
`traj_dist_le`: two trajectories from the same point at time `0` on a two-sided interval `[a,b] ∋ 0`, the first
driven by a `K`-Lipschitz field `V`, the second by `W` with `‖W - V‖ ≤ δ` along it, satisfy
`‖ψ t - φ t‖ ≤ gronwallBound 0 K δ |t| ≤ δ |t| e^{K|t|}`. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → E} {f' : E} {a b t : ℝ} (ht : t ∈ Ico a b)
    (h : HasDerivWithinAt f f' (Icc a b) t) : HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

/-- Forward half (`t ≥ 0`). -/
theorem traj_dist_fwd {V W : ℝ → E → E} {K : ℝ≥0} {a b δ : ℝ} {φ ψ : ℝ → E} (ha : a ≤ 0)
    (hV : ∀ t ∈ Icc a b, LipschitzWith K (V t))
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (V t (φ t)) (Icc a b) t)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (W t (ψ t)) (Icc a b) t)
    (hδ : ∀ t ∈ Icc a b, ‖W t (ψ t) - V t (ψ t)‖ ≤ δ) (h0 : φ 0 = ψ 0) :
    ∀ t ∈ Icc 0 b, ‖ψ t - φ t‖ ≤ gronwallBound 0 K δ t := by
  have hsub : Icc 0 b ⊆ Icc a b := Icc_subset_Icc_left ha
  have hsub' : Ico 0 b ⊆ Icc a b := Ico_subset_Icc_self.trans hsub
  have h := dist_le_of_approx_trajectories_ODE_of_mem (s := fun _ => (univ : Set E)) (K := K)
    (v := V) (f := ψ) (g := φ) (f' := fun t => W t (ψ t)) (g' := fun t => V t (φ t))
    (εf := δ) (εg := 0) (δ := 0) (a := 0) (b := b)
    (fun t ht => (hV t (hsub' ht)).lipschitzOnWith)
    (fun t ht => (hψ t (hsub ht)).continuousWithinAt.mono hsub)
    (fun t ht => hasDerivWithinAt_Ici_of_Icc ⟨ha.trans ht.1, ht.2⟩ (hψ t (hsub' ht)))
    (fun t ht => by rw [dist_eq_norm]; exact hδ t (hsub' ht))
    (fun _ _ => mem_univ _)
    (fun t ht => (hφ t (hsub ht)).continuousWithinAt.mono hsub)
    (fun t ht => hasDerivWithinAt_Ici_of_Icc ⟨ha.trans ht.1, ht.2⟩ (hφ t (hsub' ht)))
    (fun t ht => by simp)
    (fun _ _ => mem_univ _) (by rw [h0, dist_self])
  intro t ht
  have := h t ht
  rwa [dist_eq_norm, add_zero, sub_zero] at this

/-- Both halves: `‖ψ t - φ t‖ ≤ gronwallBound 0 K δ |t|` on `[a,b]`. -/
theorem traj_dist_le {V W : ℝ → E → E} {K : ℝ≥0} {a b δ : ℝ} {φ ψ : ℝ → E} (ha : a ≤ 0)
    (hb : 0 ≤ b) (hV : ∀ t ∈ Icc a b, LipschitzWith K (V t))
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (V t (φ t)) (Icc a b) t)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (W t (ψ t)) (Icc a b) t)
    (hδ : ∀ t ∈ Icc a b, ‖W t (ψ t) - V t (ψ t)‖ ≤ δ) (h0 : φ 0 = ψ 0) :
    ∀ t ∈ Icc a b, ‖ψ t - φ t‖ ≤ gronwallBound 0 K δ |t| := by
  intro t ht
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; exact traj_dist_fwd ha hV hφ hψ hδ h0 t ⟨h, ht.2⟩
  · -- reflect time: `τ = -t` on `[-b, -a]`
    have hmap : MapsTo (fun τ : ℝ => -τ) (Icc (-b) (-a)) (Icc a b) := fun τ hτ =>
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hrefl : ∀ {χ : ℝ → E} {U : ℝ → E → E},
        (∀ t ∈ Icc a b, HasDerivWithinAt χ (U t (χ t)) (Icc a b) t) →
        ∀ τ ∈ Icc (-b) (-a), HasDerivWithinAt (fun τ => χ (-τ)) ((fun σ y => -U (-σ) y) τ (χ (-τ)))
          (Icc (-b) (-a)) τ := by
      intro χ U hχ τ hτ
      have h1 := (hχ (-τ) (hmap hτ)).scomp τ ((hasDerivAt_neg τ).hasDerivWithinAt) hmap
      simpa [Function.comp_def] using h1
    have hV' : ∀ τ ∈ Icc (-b) (-a), LipschitzWith K ((fun σ y => -V (-σ) y) τ) := fun τ hτ =>
      LipschitzWith.of_dist_le_mul fun x y => by
        simp only [dist_neg_neg]; exact (hV (-τ) (hmap hτ)).dist_le_mul x y
    have := traj_dist_fwd (V := fun σ y => -V (-σ) y) (W := fun σ y => -W (-σ) y) (K := K)
      (a := -b) (b := -a) (δ := δ) (φ := fun τ => φ (-τ)) (ψ := fun τ => ψ (-τ))
      (by linarith) hV' (hrefl hφ) (hrefl hψ)
      (fun τ hτ => by
        have := hδ (-τ) (hmap hτ)
        rw [← norm_neg] at this
        convert this using 2
        abel)
      (by simpa using h0) (-t) ⟨by linarith, by linarith [ht.1]⟩
    rw [abs_of_nonpos h]
    simpa using this

/-- Explicit form `gronwallBound 0 K δ x ≤ δ x e^{K x}` (`x, δ ≥ 0`), as in the source's Gronwall display. -/
theorem gronwallBound_zero_le {K δ x : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hx : 0 ≤ x) :
    gronwallBound 0 K δ x ≤ δ * x * Real.exp (K * x) := by
  rcases hK.eq_or_lt with h | h
  · subst h; simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 h.ne']
    simp only [zero_mul, zero_add]
    have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have := Real.add_one_le_exp (-(K * x))
      have he := Real.exp_pos (K * x)
      have : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ h]
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ]

end KineticRiesz.Impl.LaneH.RemStab
