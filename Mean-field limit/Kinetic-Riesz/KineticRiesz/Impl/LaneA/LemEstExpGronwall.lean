module

public import KineticRiesz.Impl.LaneA.LemEstGronwall

/-!
# lem:est LE-8 (author A): coupled Gronwall with an exponential source

Generic tool for the LE-8 existence route (Workers/A/LEM_EST_REMAINING.txt, 8f and 8h). It is the variant of
`LemEstGronwall.coupled_gronwall` with source `a e^{b u}` in place of the constant `a`: if every curve of a family
starts at `0`, is a priori bounded, and its derivative is bounded by `K G + a e^{b u}` whenever `G` bounds ALL
curves at time `u`, then for `b > K`
  `‖φ p t‖ ≤ a e^{b t} / (b - K)`.
The factor `1 / (b - K)` makes the invariant envelope `r(t) = σ e^{b t}` of 8h close under the Picard map, by taking
`b` large. Proof: Picard majorants `G_m s = a e^{bs}/(b-K) + D0 (Ks)^m/m!`, comparison
(`image_norm_le_of_norm_deriv_right_le_deriv_boundary`), and `m → ∞`.
-/

set_option autoImplicit false

public section

open Set Filter Topology

namespace KineticRiesz.Impl.LaneA.LemEstExpGronwall

/-- Derivative of the exponential Picard majorant. -/
theorem hasDerivAt_expBound (a b K D0 : ℝ) (m : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => a * Real.exp (b * s) / (b - K) +
        D0 * (K * s) ^ (m + 1) / ((m + 1).factorial : ℝ))
      (a * (Real.exp (b * s) * b) / (b - K) + K * (D0 * (K * s) ^ m / (m.factorial : ℝ))) s := by
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (b * s)) (Real.exp (b * s) * b) s := by
    simpa using ((hasDerivAt_id s).const_mul b).exp
  have h1 : HasDerivAt (fun s : ℝ => a * Real.exp (b * s) / (b - K))
      (a * (Real.exp (b * s) * b) / (b - K)) s := (h2.const_mul a).div_const (b - K)
  exact h1.add (LaneA.hasDerivAt_powFact D0 K m s)

/-- **Coupled Gronwall with exponential source.** -/
theorem exp_gronwall {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T K a b D0 : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hKb : K < b) {φ φ' : ι → ℝ → E} (h0 : ∀ i, φ i 0 = 0)
    (hφ : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (φ i) (φ' i t) (Icc 0 T) t)
    (hD0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ‖φ i t‖ ≤ D0)
    (hcl : ∀ u ∈ Icc (0 : ℝ) T, ∀ G : ℝ, 0 ≤ G → (∀ j, ‖φ j u‖ ≤ G) →
      ∀ i, ‖φ' i u‖ ≤ K * G + a * Real.exp (b * u)) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ‖φ i t‖ ≤ a * Real.exp (b * t) / (b - K) := by
  intro i₀ t₀ ht₀
  have hD0n : 0 ≤ D0 := (norm_nonneg _).trans (hD0 i₀ t₀ ht₀)
  have hbK : 0 < b - K := sub_pos.2 hKb
  set G : ℕ → ℝ → ℝ := fun m s => a * Real.exp (b * s) / (b - K) + D0 * (K * s) ^ m / (m.factorial : ℝ)
    with hGdef
  have gnn : ∀ (m : ℕ) (s : ℝ), 0 ≤ s → 0 ≤ G m s := fun m s hs =>
    add_nonneg (div_nonneg (mul_nonneg ha (Real.exp_pos _).le) hbK.le)
      (div_nonneg (mul_nonneg hD0n (pow_nonneg (mul_nonneg hK hs) m)) (Nat.cast_nonneg _))
  have ind : ∀ m : ℕ, ∀ j, ∀ t ∈ Icc (0 : ℝ) T, ‖φ j t‖ ≤ G m t := by
    intro m
    induction m with
    | zero =>
      intro j t ht
      have h1 : 0 ≤ a * Real.exp (b * t) / (b - K) :=
        div_nonneg (mul_nonneg ha (Real.exp_pos _).le) hbK.le
      have := hD0 j t ht
      simp only [hGdef, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      linarith
    | succ m ih =>
      intro j t ht
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := φ j) (f' := φ' j) (B := G (m + 1))
        (B' := fun s => a * (Real.exp (b * s) * b) / (b - K) +
          K * (D0 * (K * s) ^ m / (m.factorial : ℝ)))
        (fun s hs => (hφ j s hs).continuousWithinAt)
        (fun s hs => (hφ j s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hs))
        ?_ (fun s => hasDerivAt_expBound a b K D0 m s) (fun s hs => ?_) ht
      · simp only [h0, norm_zero, hGdef]
        simp only [mul_zero, zero_pow (Nat.succ_ne_zero m), zero_div, add_zero]
        exact div_nonneg (mul_nonneg ha (Real.exp_pos _).le) hbK.le
      have hs' := Ico_subset_Icc_self hs
      have hc := hcl s hs' (G m s) (gnn m s hs.1) (fun j' => ih j' s hs')
      refine (hc j).trans (le_of_eq ?_)
      simp only [hGdef]
      field_simp
      ring
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (K * t₀)).const_mul D0
  rw [mul_zero] at hlim
  have hlim' := hlim.const_add (a * Real.exp (b * t₀) / (b - K))
  rw [add_zero] at hlim'
  exact ge_of_tendsto' hlim' fun m => by
    have := ind m i₀ t₀ ht₀
    simp only [hGdef] at this
    rw [← mul_div_assoc]
    exact this

end KineticRiesz.Impl.LaneA.LemEstExpGronwall
