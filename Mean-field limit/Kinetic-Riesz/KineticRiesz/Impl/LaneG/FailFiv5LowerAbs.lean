module

public import KineticRiesz.Impl.LaneG.FailFiv5Chart

/-!
# th:failure (iv), Fiv5 [CHART-LOWER] piece L1: abstract finish of the inverse-derivative bound (lane F)

Source l.6650-6693 (the derivative of the output map is a block matrix; eliminate the first columns; "the original output
map therefore has inverse derivative bounded by a fixed power of `N`"). Plan: notes/CHART_LOWER_PLAN.txt (PRD-77 route).
* `exists_leftInv_of_lower`: a square block with a lower bound `ℓ‖u‖ ≤ ‖A u‖` (equal finite dimensions) has a continuous
  left inverse of norm `≤ ℓ⁻¹` (needed by the Schur elimination, which takes an exact left inverse of `A`);
* `rowop_lower`: the row operation `(x, y) ↦ (x, y − Λ x)` costs at most a factor `2 + ‖Λ‖`;
* `fiv5F_fderiv_apply`, `fiv5F_lower_of_out`: transfer of a lower bound for `fderiv fiv5Out` to the coordinate map `fiv5F`
  (fixed coordinate isomorphisms; the constant depends only on `d`, `k`).
UNCONDITIONAL. Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open KineticRiesz KineticRiesz.LaneG

/-- A square block with a lower bound has a continuous left inverse of norm `≤ ℓ⁻¹`. -/
theorem exists_leftInv_of_lower {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (A : U →L[ℝ] X) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hA : ∀ u, ℓ * ‖u‖ ≤ ‖A u‖) (hdim : Module.finrank ℝ U = Module.finrank ℝ X) :
    ∃ Ainv : X →L[ℝ] U, (∀ u, Ainv (A u) = u) ∧ ‖Ainv‖ ≤ ℓ⁻¹ := by
  have hinj : Function.Injective (A : U →ₗ[ℝ] X) := by
    intro u₁ u₂ h
    have h0 : A (u₁ - u₂) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr h
    have := hA (u₁ - u₂)
    rw [h0, norm_zero] at this
    have : ‖u₁ - u₂‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (u₁ - u₂)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  set e := LinearMap.linearEquivOfInjective (A : U →ₗ[ℝ] X) hinj hdim
  refine ⟨LinearMap.toContinuousLinearMap (e.symm : X →ₗ[ℝ] U), fun u => ?_, ?_⟩
  · change e.symm (A u) = u
    have : A u = e u := rfl
    rw [this, LinearEquiv.symm_apply_apply]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    change ‖e.symm x‖ ≤ ℓ⁻¹ * ‖x‖
    have hx : A (e.symm x) = x := by
      change e (e.symm x) = x
      exact LinearEquiv.apply_symm_apply e x
    have := hA (e.symm x)
    rw [hx] at this
    rw [le_inv_mul_iff₀ hℓ]
    exact this

/-- The row operation `(x, y) ↦ (x, y − Λ x)` changes norms by at most the factor `2 + ‖Λ‖`. -/
theorem rowop_lower {Z X E : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Z → X × E) (Λ : X →L[ℝ] E) {τ : ℝ} (ζ : Z)
    (h : τ * ‖ζ‖ ≤ ‖(M ζ).1‖ + ‖(M ζ).2 - Λ (M ζ).1‖) : τ * ‖ζ‖ ≤ (2 + ‖Λ‖) * ‖M ζ‖ := by
  have h1 : ‖(M ζ).1‖ ≤ ‖M ζ‖ := norm_fst_le _
  have h2 : ‖(M ζ).2‖ ≤ ‖M ζ‖ := norm_snd_le _
  have h3 : ‖Λ (M ζ).1‖ ≤ ‖Λ‖ * ‖M ζ‖ :=
    (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  have h4 : ‖(M ζ).2 - Λ (M ζ).1‖ ≤ ‖M ζ‖ + ‖Λ‖ * ‖M ζ‖ := (norm_sub_le _ _).trans (add_le_add h2 h3)
  nlinarith

variable {d : ℕ}

/-- The derivative of the coordinate map `fiv5F` (no differentiability needed: the coordinates are isomorphisms). -/
theorem fiv5F_fderiv_apply (lam H : ℝ) {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2)
    (x v : Fin (2 * d * k) → ℝ) :
    fderiv ℝ (fiv5F lam H hkn hk l σ ρ pr pat) x v =
      (fiv5OutE d k hk).symm
        (fderiv ℝ (fiv5Out lam H hkn hk l σ ρ pr pat) (fiv5InE d k hk x) (fiv5InE d k hk v)) := by
  have h1 : fiv5F lam H hkn hk l σ ρ pr pat =
      (fiv5OutE d k hk).symm ∘ (fiv5Out lam H hkn hk l σ ρ pr pat ∘ fiv5InE d k hk) := rfl
  rw [h1, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

/-- Coordinate constant of the chart (depends only on `d`, `k`). -/
@[expose] def fiv5CoordConst (d k : ℕ) (hk : 2 ≤ k) : ℝ :=
  ‖((fiv5OutE d k hk) : (Fin (2 * d * k) → ℝ) →L[ℝ] Fiv5Out d k)‖ *
    ‖(((fiv5InE d k hk).symm) : Fiv5In d k →L[ℝ] (Fin (2 * d * k) → ℝ))‖ + 1

theorem fiv5CoordConst_pos (d k : ℕ) (hk : 2 ≤ k) : 0 < fiv5CoordConst d k hk := by
  unfold fiv5CoordConst
  positivity

/-- **Transfer.** A lower bound `ℓ ‖ζ‖ ≤ ‖D fiv5Out ζ‖` at `fiv5InE x` gives
`(ℓ / fiv5CoordConst) ‖v‖ ≤ ‖D fiv5F x v‖`. -/
theorem fiv5F_lower_of_out (lam H : ℝ) {n k : ℕ} (hkn : k ≤ n) (hk : 2 ≤ k) (l : Fin n) (σ : ℝ)
    (ρ : Fin n → Pos d × Pos d × PairParam d) (pr : ℝ × ℝ × Pos d) (pat : Fin (k - 2) → Fin 2)
    (x : Fin (2 * d * k) → ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hM : ∀ ζ, ℓ * ‖ζ‖ ≤ ‖fderiv ℝ (fiv5Out lam H hkn hk l σ ρ pr pat) (fiv5InE d k hk x) ζ‖)
    (v : Fin (2 * d * k) → ℝ) :
    ℓ / fiv5CoordConst d k hk * ‖v‖ ≤ ‖fderiv ℝ (fiv5F lam H hkn hk l σ ρ pr pat) x v‖ := by
  set Eo : (Fin (2 * d * k) → ℝ) →L[ℝ] Fiv5Out d k := (fiv5OutE d k hk : (Fin (2 * d * k) → ℝ) →L[ℝ] Fiv5Out d k)
  set Ei : Fiv5In d k →L[ℝ] (Fin (2 * d * k) → ℝ) := ((fiv5InE d k hk).symm : Fiv5In d k →L[ℝ] (Fin (2 * d * k) → ℝ))
  set M := fderiv ℝ (fiv5Out lam H hkn hk l σ ρ pr pat) (fiv5InE d k hk x)
  have hC : fiv5CoordConst d k hk = ‖Eo‖ * ‖Ei‖ + 1 := by
    rfl
  have hCpos := fiv5CoordConst_pos d k hk
  rw [fiv5F_fderiv_apply]
  set y := (fiv5OutE d k hk).symm (M (fiv5InE d k hk v))
  have hy : M (fiv5InE d k hk v) = Eo y := by simp [y, Eo]
  have hv : v = Ei (fiv5InE d k hk v) := by simp [Ei]
  have h1 : ‖v‖ ≤ ‖Ei‖ * ‖fiv5InE d k hk v‖ := by
    conv_lhs => rw [hv]
    exact Ei.le_opNorm _
  have h2 : ℓ * ‖fiv5InE d k hk v‖ ≤ ‖Eo‖ * ‖y‖ := by
    have := hM (fiv5InE d k hk v)
    rw [hy] at this
    exact this.trans (Eo.le_opNorm _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hCpos, hC]
  have hEo := norm_nonneg Eo
  have hEi := norm_nonneg Ei
  have hy0 := norm_nonneg y
  have hv0 := norm_nonneg (fiv5InE d k hk v)
  calc ℓ * ‖v‖ ≤ ℓ * (‖Ei‖ * ‖fiv5InE d k hk v‖) := mul_le_mul_of_nonneg_left h1 hℓ
    _ = ‖Ei‖ * (ℓ * ‖fiv5InE d k hk v‖) := by ring
    _ ≤ ‖Ei‖ * (‖Eo‖ * ‖y‖) := mul_le_mul_of_nonneg_left h2 hEi
    _ ≤ ‖y‖ * (‖Eo‖ * ‖Ei‖ + 1) := by nlinarith [mul_nonneg hEo hEi]

end KineticRiesz.Impl.LaneG.FailEnt
