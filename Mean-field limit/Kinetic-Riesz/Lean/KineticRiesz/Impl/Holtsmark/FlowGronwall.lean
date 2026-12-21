module

public import Mathlib

/- Provenance: ported by lane D from Holtsmark commit 64101df08f34530bccdaaeb276df60b1aee1cf0c,
   file lean/CoulombTracking/LaneA/FlowGronwall.lean, source sha256 c854753541eaea016a5d816f5d4cacde98c0d05c1c6f6d95c44e386d9ce1f5ae.
   Mechanical changes: module header, public imports, namespace Coulomb.LaneA ->
   KineticRiesz.Impl.Holtsmark, @[expose] on defs, autoImplicit false, public section.
   Non-mechanical repairs (if any) are logged in Workers/D/HOLTSMARK_PORT.md. -/

set_option autoImplicit false

public section

/-!
# Lane A: integral Gronwall inequality

`gronwall_integral`: a continuous on `[0,T]` with `φ t ≤ A + L ∫₀ᵗ φ` satisfies
`φ t ≤ A exp(L t)` (for `A, L ≥ 0`).  Derived from Mathlib's differential Gronwall lemma.
All declarations are unconditional.
-/

open MeasureTheory Set Filter Topology intervalIntegral Real

namespace KineticRiesz.Impl.Holtsmark

/-- Integral form of Gronwall's inequality on `[0,T]`. -/
theorem gronwall_integral {φ : ℝ → ℝ} {T A L : ℝ} (hL : 0 ≤ L)
    (hφ : ContinuousOn φ (Icc 0 T))
    (h : ∀ t ∈ Icc (0 : ℝ) T, φ t ≤ A + L * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Icc (0 : ℝ) T, φ t ≤ A * Real.exp (L * t) := by
  rcases lt_or_ge T 0 with hT | hT
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hT)
  have hcl : ∀ s : ℝ, max 0 (min s T) ∈ Icc (0 : ℝ) T := fun s =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hceq : ∀ s ∈ Icc (0 : ℝ) T, max 0 (min s T) = s := fun s hs => by
    rw [min_eq_left hs.2, max_eq_right hs.1]
  set φ' : ℝ → ℝ := fun s => φ (max 0 (min s T)) with hφ'
  have hφ'c : Continuous φ' :=
    hφ.comp_continuous (by fun_prop) hcl
  have hφ'eq : ∀ s ∈ Icc (0 : ℝ) T, φ' s = φ s := fun s hs => by simp [hφ', hceq s hs]
  set f : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, φ' s with hf
  have hfint : ∀ t ∈ Icc (0 : ℝ) T, f t = ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    refine intervalIntegral.integral_congr fun s hs => ?_
    refine hφ'eq s ?_
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hfc : Continuous f :=
    intervalIntegral.continuous_primitive (fun a b => hφ'c.intervalIntegrable a b) 0
  have hfd : ∀ x, HasDerivAt f (φ' x) x := fun x =>
    (hφ'c.integral_hasStrictDerivAt 0 x).hasDerivAt
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := φ') (δ := 0) (K := L)
    (ε := A) (a := 0) (b := T) hfc.continuousOn
    (fun x _ r hr => (hfd x).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [hf]) (fun x hx => by
      have := h x ⟨hx.1, hx.2.le⟩
      rw [hφ'eq x ⟨hx.1, hx.2.le⟩, ← hfint x ⟨hx.1, hx.2.le⟩] at *
      linarith)
  intro t ht
  have hft := key t ht
  rw [sub_zero] at hft
  have h1 := h t ht
  rw [← hfint t ht] at h1
  by_cases hL0 : L = 0
  · subst hL0
    rw [gronwallBound_K0] at hft
    simp at h1 ⊢
    linarith
  · rw [gronwallBound_of_K_ne_0 hL0] at hft
    simp only [zero_mul, zero_add] at hft
    have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have : L * f t ≤ A * (Real.exp (L * t) - 1) := by
      calc L * f t ≤ L * (A / L * (Real.exp (L * t) - 1)) := mul_le_mul_of_nonneg_left hft hL
        _ = A * (Real.exp (L * t) - 1) := by field_simp
    linarith

end KineticRiesz.Impl.Holtsmark
