module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # Lane H checked helper: rem:stability node RS5, part a (interpolation of derivatives)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability).
Source: rem:stability l.9859-9868 (convergence "through six phase derivatives" and then of every order from the bounds at every
fixed order). This file is the elementary step used by either route for the convergence: uniform convergence of the
functions plus bounds at every order give uniform convergence of every derivative.
* `norm_fderiv_le_interp`: Landau, `‖Dg z‖ ≤ 2 sup‖g‖ / h + M h` when `Dg` is `M`-Lipschitz (mean value inequality twice).
* `norm_iteratedFDeriv_succ_le_interp`: the same one order up, `‖D^{n+1} f‖ ≤ 2 sup‖D^n f‖ / h + h sup‖D^{n+2} f‖`.
* `interp_eventually`: for a family `g j t` (`t ∈ S j`) of smooth maps, uniform convergence to `0` eventually in `j` and
  eventual uniform bounds of every order give uniform convergence to `0` of every derivative.
Pure analysis; no frozen statement. -/

set_option autoImplicit false

public section

open Set Filter

namespace KineticRiesz.Impl.LaneH.RemStab

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Landau interpolation.** If `‖g‖ ≤ ε` and `Dg` is `M`-Lipschitz, then `‖Dg z‖ ≤ 2ε/h + M h` for every `h > 0`. -/
theorem norm_fderiv_le_interp {g : E → F} (hd : Differentiable ℝ g) {ε M h : ℝ} (hh : 0 < h) (hM0 : 0 ≤ M)
    (hε : ∀ z, ‖g z‖ ≤ ε) (hL : ∀ y z, ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ M * ‖y - z‖) (z : E) :
    ‖fderiv ℝ g z‖ ≤ 2 * ε / h + M * h := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε z)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun e he => ?_
  set L := fderiv ℝ g z with hLdef
  have hψ : ∀ y, HasFDerivAt (fun y => g y - L (y - z)) (fderiv ℝ g y - L) y := fun y => by
    have h2 : HasFDerivAt (fun y => L (y - z)) L y := by
      have := L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z)
      rwa [ContinuousLinearMap.comp_id] at this
    exact (hd y).hasFDerivAt.sub h2
  have hseg : ∀ y ∈ segment ℝ z (z + h • e), ‖fderiv ℝ g y - L‖ ≤ M * h := fun y hy => by
    refine (hL y z).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [segment_eq_image'] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hθ.1, abs_of_pos hh, he, mul_one]
    nlinarith [hθ.2]
  have hmv := (convex_segment z (z + h • e)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hψ y).hasFDerivWithinAt) hseg (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [add_sub_cancel_left, sub_self, map_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hh, he, mul_one,
    map_smul] at hmv
  have h1 : h • L e = g (z + h • e) - g z - (g (z + h • e) - h • L e - g z) := by abel
  have h2 : ‖h • L e‖ ≤ ‖g (z + h • e)‖ + ‖g z‖ + M * h * h := by
    rw [h1]
    have := norm_sub_le (g (z + h • e) - g z) (g (z + h • e) - h • L e - g z)
    have := norm_sub_le (g (z + h • e)) (g z)
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at h2
  have h3 : h * ‖L e‖ ≤ 2 * ε + M * h * h := by linarith [hε (z + h • e), hε z]
  rw [show 2 * ε / h + M * h = (2 * ε + M * h * h) / h by field_simp, le_div_iff₀ hh]
  linarith

/-- Landau one order up: `‖D^{n+1} f z‖ ≤ 2ε/h + M h` from `‖D^n f‖ ≤ ε` and `‖D^{n+2} f‖ ≤ M`. -/
theorem norm_iteratedFDeriv_succ_le_interp {f : E → F} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ)
    {ε M h : ℝ} (hh : 0 < h) (hM0 : 0 ≤ M) (hε : ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ ε)
    (hM : ∀ z, ‖iteratedFDeriv ℝ (n + 2) f z‖ ≤ M) (z : E) :
    ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ 2 * ε / h + M * h := by
  have hd : ∀ m : ℕ, Differentiable ℝ (iteratedFDeriv ℝ m f) := fun m =>
    hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m))
  rw [← norm_fderiv_iteratedFDeriv]
  refine norm_fderiv_le_interp (hd n) hh hM0 hε (fun y z' => ?_) z
  rw [fderiv_iteratedFDeriv, Function.comp_apply, Function.comp_apply, ← LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.norm_map]
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd (n + 1) x) (fun x _ => ?_) convex_univ
    (mem_univ z') (mem_univ y)
  rw [norm_fderiv_iteratedFDeriv]
  exact hM x

/-- **RS5-a.** Uniform convergence to `0` plus eventual uniform bounds of every order give uniform convergence to `0` of
every derivative, for a family `g j t`, `t ∈ S j`, eventually in `j`. -/
theorem interp_eventually {g : ℕ → ℝ → E → F} {S : ℕ → Set ℝ}
    (hsm : ∀ j, ∀ t ∈ S j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g j t))
    (hb : ∀ i : ℕ, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ t ∈ S j, ∀ z, ‖iteratedFDeriv ℝ i (g j t) z‖ ≤ C)
    (h0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ S j, ∀ z, ‖g j t z‖ < ε) :
    ∀ i : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ S j, ∀ z, ‖iteratedFDeriv ℝ i (g j t) z‖ < ε := by
  intro i
  induction i with
  | zero =>
    intro ε hε
    filter_upwards [h0 ε hε] with j hj t ht z
    rw [norm_iteratedFDeriv_zero]; exact hj t ht z
  | succ i ih =>
    intro ε hε
    obtain ⟨C, hC⟩ := hb (i + 2)
    set M : ℝ := max C 1 with hMdef
    have hM1 : 1 ≤ M := le_max_right _ _
    set h : ℝ := ε / (2 * M) with hhdef
    have hh : 0 < h := by positivity
    set δ : ℝ := ε * h / 8 with hδdef
    have hδ : 0 < δ := by positivity
    filter_upwards [ih δ hδ, hC] with j hj hCj t ht z
    have h1 := norm_iteratedFDeriv_succ_le_interp (hsm j t ht) i hh (by linarith) (ε := δ)
      (fun z' => (hj t ht z').le) (fun z' => (hCj t ht z').trans (le_max_left _ _)) z
    have h2 : 2 * δ / h = ε / 4 := by rw [hδdef]; field_simp; ring
    have h3 : M * h = ε / 2 := by rw [hhdef]; field_simp
    rw [h2, h3] at h1
    linarith

end KineticRiesz.Impl.LaneH.RemStab
