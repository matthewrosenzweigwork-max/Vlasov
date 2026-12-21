module

public import KineticRiesz.Impl.LaneA.LemEstClose

/-!
# lem:est LE-9b, part 2 (author A): an abstract coupled Gronwall inequality

The Picard-iteration core of `LemEstClose.multiFlow_close_of_force_close`, stated for an arbitrary family of
curves `φ i` (any index type) in a normed space: if every `φ i` starts at `0`, is a priori bounded by `D0`, and
its derivative is bounded by `K g + a` whenever `g` bounds ALL curves of the family at the same time, then
`‖φ i t‖ ≤ a t e^{K t}`. Used at the `C¹` level of PRD-67's Lagrangian route (9b-2: `φ` = mixed differences of
the flow gap over pairs of initial points, scaled by their distance) and at the `C^{1,1}` level (9b-3).

Constants (PRD-67 P-2): the bound uses only `K` and `a`; the a priori bound `D0` (which may be per-flow) does
not enter it.
-/

set_option autoImplicit false

public section

open Set Filter Topology

namespace KineticRiesz.Impl.LaneA.LemEstGronwall

/-- **Coupled Gronwall.** -/
theorem coupled_gronwall {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T K a D0 : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) {φ φ' : ι → ℝ → E} (h0 : ∀ i, φ i 0 = 0)
    (hφ : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (φ i) (φ' i t) (Icc 0 T) t)
    (hD0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ‖φ i t‖ ≤ D0)
    (hcl : ∀ g : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ g t) →
      (∀ j, ∀ t ∈ Icc (0 : ℝ) T, ‖φ j t‖ ≤ g t) →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ‖φ' i t‖ ≤ K * g t + a) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ‖φ i t‖ ≤ a * t * Real.exp (K * t) := by
  intro i₀ t₀ ht₀
  have hD0n : 0 ≤ D0 := (norm_nonneg _).trans (hD0 i₀ t₀ ht₀)
  set G : ℕ → ℝ → ℝ := fun m s => a * s * Real.exp (K * s) + D0 * (K * s) ^ m / (m.factorial : ℝ)
    with hGdef
  have gnn : ∀ (m : ℕ) (s : ℝ), 0 ≤ s → 0 ≤ G m s := fun m s hs =>
    add_nonneg (mul_nonneg (mul_nonneg ha hs) (Real.exp_pos _).le)
      (div_nonneg (mul_nonneg hD0n (pow_nonneg (mul_nonneg hK hs) m)) (Nat.cast_nonneg _))
  have ind : ∀ m : ℕ, ∀ j, ∀ t ∈ Icc (0 : ℝ) T, ‖φ j t‖ ≤ G m t := by
    intro m
    induction m with
    | zero =>
      intro j t ht
      have h1 : 0 ≤ a * t * Real.exp (K * t) :=
        mul_nonneg (mul_nonneg ha ht.1) (Real.exp_pos _).le
      have := hD0 j t ht
      simp only [hGdef, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      linarith
    | succ m ih =>
      have hc := hcl (G m) (fun s hs => gnn m s hs.1) ih
      intro j t ht
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := φ j) (f' := φ' j) (B := G (m + 1))
        (B' := fun s => a * Real.exp (K * s) + a * s * (Real.exp (K * s) * K) +
          K * (D0 * (K * s) ^ m / (m.factorial : ℝ)))
        (fun s hs => (hφ j s hs).continuousWithinAt)
        (fun s hs => (hφ j s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hs))
        (by simp [h0, hGdef])
        (fun s => LemEstClose.hasDerivAt_closeBound a K D0 m s) (fun s hs => ?_) ht
      have hs' := Ico_subset_Icc_self hs
      have hexp : 1 ≤ Real.exp (K * s) := Real.one_le_exp (mul_nonneg hK hs.1)
      have hgd : G m s = a * s * Real.exp (K * s) + D0 * (K * s) ^ m / (m.factorial : ℝ) := rfl
      have h1 : a ≤ a * Real.exp (K * s) := le_mul_of_one_le_right ha hexp
      refine (hc j s hs').trans ?_
      rw [hgd]
      nlinarith
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (K * t₀)).const_mul D0
  rw [mul_zero] at hlim
  have hlim' := hlim.const_add (a * t₀ * Real.exp (K * t₀))
  rw [add_zero] at hlim'
  exact ge_of_tendsto' hlim' fun m => by
    have := ind m i₀ t₀ ht₀
    simp only [hGdef] at this
    rw [← mul_div_assoc]
    exact this

end KineticRiesz.Impl.LaneA.LemEstGronwall
