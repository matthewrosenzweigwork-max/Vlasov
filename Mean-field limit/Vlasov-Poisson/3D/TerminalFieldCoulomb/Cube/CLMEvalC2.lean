import Mathlib

/-!
# `C²` bounds for continuous-linear-map evaluation (A57 item 2 / A61 remainder; the corresponding source passage, the corresponding source passage)

For `A : X → (Y →L[ℝ] ℝ)` of class `C²` with bounded `A, DA, D²A` and `c : X → Y` of class `C²` with
bounded `c, Dc, D²c`, the evaluation `z ↦ A z (c z)` is `C²` with explicit bounds
(`contDiff_two_clm_apply_bounds`), obtained from the registered Mathlib Leibniz estimate
`norm_iteratedFDeriv_clm_apply`.  `norm_iteratedFDeriv_comp_clm_le` is the bound for the
composition with a continuous linear map of norm at most `ℓ` (used to pull back along coordinate
projections and the `Phase`/`Phase1` identification).  `continuous_clm_apply_param` is the
parameter-continuity statement.
-/

namespace TerminalFieldCoulomb.Cube

open Function

section CLMEval

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- `‖D²f‖` in `fderiv ∘ fderiv` form equals the iterated-derivative norm of order two. -/
theorem norm_fderiv_fderiv_eq_iter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → F) (z : X) : ‖fderiv ℝ (fderiv ℝ f) z‖ = ‖iteratedFDeriv ℝ 2 f z‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

set_option maxSynthPendingDepth 4 in
/-- `‖D³f‖` in `fderiv ∘ fderiv ∘ fderiv` form equals the iterated-derivative norm of order three. -/
theorem norm_fderiv_fderiv_fderiv_eq_iter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → F) (z : X) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ = ‖iteratedFDeriv ℝ 3 f z‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1),
    norm_iteratedFDeriv_one]

/-- Composition with a continuous linear map `L` of norm at most `ℓ`: `‖Dⁱ(g ∘ L)(z)‖ ≤ ‖Dⁱg(L z)‖ ℓⁱ`. -/
theorem norm_iteratedFDeriv_comp_clm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {g : Y → F} (hg : ContDiff ℝ n g) (L : X →L[ℝ] Y) {ℓ : ℝ} (hℓ : ‖L‖ ≤ ℓ)
    (z : X) {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    ‖iteratedFDeriv ℝ i (g ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ i g (L z)‖ * ℓ ^ i := by
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right L hg z hi]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hℓ _) (norm_nonneg _)

set_option maxSynthPendingDepth 4 in
/-- **`C²` bounds for CLM evaluation.** For `A ∈ C²(X, Y →L ℝ)` and `c ∈ C²(X, Y)` with bounded
derivatives of orders `0, 1, 2`, the map `z ↦ A z (c z)` is `C²` with the Leibniz bounds
`a₀c₀`, `a₀c₁ + a₁c₀`, `a₀c₂ + 2a₁c₁ + a₂c₀`. -/
theorem contDiff_two_clm_apply_bounds {A : X → Y →L[ℝ] ℝ} {c : X → Y} (hA : ContDiff ℝ 2 A)
    (hc : ContDiff ℝ 2 c) {a₀ a₁ a₂ c₀ c₁ c₂ : ℝ} (ha₀ : ∀ z, ‖A z‖ ≤ a₀)
    (ha₁ : ∀ z, ‖fderiv ℝ A z‖ ≤ a₁) (ha₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ A) z‖ ≤ a₂)
    (hc₀ : ∀ z, ‖c z‖ ≤ c₀) (hc₁ : ∀ z, ‖fderiv ℝ c z‖ ≤ c₁)
    (hc₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ c) z‖ ≤ c₂) :
    ContDiff ℝ 2 (fun z => A z (c z)) ∧ (∀ z, |A z (c z)| ≤ a₀ * c₀) ∧
      (∀ z, ‖fderiv ℝ (fun z => A z (c z)) z‖ ≤ a₀ * c₁ + a₁ * c₀) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => A z (c z))) z‖ ≤ a₀ * c₂ + 2 * (a₁ * c₁) + a₂ * c₀ := by
  have e0 : ∀ z, ‖A z‖ = ‖iteratedFDeriv ℝ 0 A z‖ := fun z => by rw [norm_iteratedFDeriv_zero]
  have e1 : ∀ z, ‖fderiv ℝ A z‖ = ‖iteratedFDeriv ℝ 1 A z‖ := fun z => by
    rw [norm_iteratedFDeriv_one]
  have e2 : ∀ z, ‖fderiv ℝ (fderiv ℝ A) z‖ = ‖iteratedFDeriv ℝ 2 A z‖ := fun z =>
    norm_fderiv_fderiv_eq_iter A z
  have f0 : ∀ z, ‖c z‖ = ‖iteratedFDeriv ℝ 0 c z‖ := fun z => by rw [norm_iteratedFDeriv_zero]
  have f1 : ∀ z, ‖fderiv ℝ c z‖ = ‖iteratedFDeriv ℝ 1 c z‖ := fun z => by
    rw [norm_iteratedFDeriv_one]
  have f2 : ∀ z, ‖fderiv ℝ (fderiv ℝ c) z‖ = ‖iteratedFDeriv ℝ 2 c z‖ := fun z =>
    norm_fderiv_fderiv_eq_iter c z
  have pa0 : ∀ z, 0 ≤ a₀ := fun z => (norm_nonneg _).trans (ha₀ z)
  have pa1 : ∀ z, 0 ≤ a₁ := fun z => (norm_nonneg _).trans (ha₁ z)
  have pa2 : ∀ z, 0 ≤ a₂ := fun z => (norm_nonneg _).trans (ha₂ z)
  have pc0 : ∀ z, 0 ≤ c₀ := fun z => (norm_nonneg _).trans (hc₀ z)
  have pc1 : ∀ z, 0 ≤ c₁ := fun z => (norm_nonneg _).trans (hc₁ z)
  have pc2 : ∀ z, 0 ≤ c₂ := fun z => (norm_nonneg _).trans (hc₂ z)
  refine ⟨hA.clm_apply hc, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have := norm_iteratedFDeriv_clm_apply (n := 0) hA hc z (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self,
      Nat.cast_one, one_mul, Nat.sub_zero, norm_iteratedFDeriv_zero] at this
    rw [← Real.norm_eq_abs]
    exact this.trans (mul_le_mul (ha₀ z) (hc₀ z) (norm_nonneg _) (pa0 z))
  · have := norm_iteratedFDeriv_clm_apply (n := 1) hA hc z (by norm_num)
    rw [norm_iteratedFDeriv_one] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.cast_one, one_mul] at this
    refine this.trans ?_
    have h1 : ‖iteratedFDeriv ℝ 0 A z‖ * ‖iteratedFDeriv ℝ (1 - 0) c z‖ ≤ a₀ * c₁ := by
      rw [Nat.sub_zero, ← e0, ← f1]; exact mul_le_mul (ha₀ z) (hc₁ z) (norm_nonneg _) (pa0 z)
    have h2 : ‖iteratedFDeriv ℝ 1 A z‖ * ‖iteratedFDeriv ℝ (1 - 1) c z‖ ≤ a₁ * c₀ := by
      rw [Nat.sub_self, ← e1, ← f0]; exact mul_le_mul (ha₁ z) (hc₀ z) (norm_nonneg _) (pa1 z)
    linarith
  · rw [norm_fderiv_fderiv_eq_iter]
    have := norm_iteratedFDeriv_clm_apply (n := 2) hA hc z (by norm_num)
    refine this.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self]
    have h1 : ‖iteratedFDeriv ℝ 0 A z‖ * ‖iteratedFDeriv ℝ (2 - 0) c z‖ ≤ a₀ * c₂ := by
      rw [Nat.sub_zero, ← e0, ← f2]; exact mul_le_mul (ha₀ z) (hc₂ z) (norm_nonneg _) (pa0 z)
    have h2 : ‖iteratedFDeriv ℝ 1 A z‖ * ‖iteratedFDeriv ℝ (2 - 1) c z‖ ≤ a₁ * c₁ := by
      rw [show 2 - 1 = 1 from rfl, ← e1, ← f1]
      exact mul_le_mul (ha₁ z) (hc₁ z) (norm_nonneg _) (pa1 z)
    have h3 : ‖iteratedFDeriv ℝ 2 A z‖ * ‖iteratedFDeriv ℝ (2 - 2) c z‖ ≤ a₂ * c₀ := by
      rw [Nat.sub_self, ← e2, ← f0]; exact mul_le_mul (ha₂ z) (hc₀ z) (norm_nonneg _) (pa2 z)
    norm_num [Nat.choose] at *
    nlinarith

omit [NormedSpace ℝ X] in
/-- **Continuity in parameters** of CLM evaluation: if `A` and `c` depend continuously on a
parameter `p` and on the point `z`, so does `(p, z) ↦ A p z (c p z)`. -/
theorem continuous_clm_apply_param {P : Type*} [TopologicalSpace P] {A : P → X → Y →L[ℝ] ℝ}
    {c : P → X → Y} (hA : Continuous (uncurry A)) (hc : Continuous (uncurry c)) :
    Continuous fun q : P × X => A q.1 q.2 (c q.1 q.2) :=
  Continuous.clm_apply hA hc

end CLMEval

end TerminalFieldCoulomb.Cube
