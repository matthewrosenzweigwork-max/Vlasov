import Mathlib

/-!
# Second-order Taylor remainder (for `pres_backward_equation`, the corresponding source passage)

`taylor2_remainder`: if `f` is twice differentiable everywhere and `‖f''(x) - f''(z)‖ ≤ ε` on
`closedBall z ‖Δ‖`, then `|f(z + Δ) - f(z) - f'(z) Δ - ½ f''(z) Δ Δ| ≤ ε ‖Δ‖²`.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem taylor2_remainder {f : X → ℝ} {f' : X → X →L[ℝ] ℝ} {f'' : X → X →L[ℝ] X →L[ℝ] ℝ}
    (hf : ∀ x, HasFDerivAt f (f' x) x) (hf' : ∀ x, HasFDerivAt f' (f'' x) x) (z Δ : X) {ε : ℝ}
    (hε : ∀ x ∈ closedBall z ‖Δ‖, ‖f'' x - f'' z‖ ≤ ε) :
    |f (z + Δ) - f z - f' z Δ - (1 / 2) * f'' z Δ Δ| ≤ ε * ‖Δ‖ ^ 2 := by
  set S := closedBall z ‖Δ‖
  have hS : Convex ℝ S := convex_closedBall z ‖Δ‖
  have hzS : z ∈ S := mem_closedBall_self (norm_nonneg _)
  have hΔS : z + Δ ∈ S := by simp [S, mem_closedBall, dist_eq_norm]
  have hε0 : 0 ≤ ε := (ContinuousLinearMap.opNorm_nonneg _).trans (hε z hzS)
  have hsymm : ∀ v w, f'' z v w = f'' z w v := second_derivative_symmetric hf (hf' z)
  -- `h x = f' x - f''(z)(x - z)`
  set h : X → X →L[ℝ] ℝ := fun x => f' x - f'' z (x - z) with hh
  have hhd : ∀ x, HasFDerivAt h (f'' x - f'' z) x := by
    intro x
    have h2 : HasFDerivAt (fun x => f'' z (x - z)) (f'' z) x := by
      have := (f'' z).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
      rwa [ContinuousLinearMap.comp_id] at this
    exact (hf' x).sub h2
  have hhb : ∀ x ∈ S, ‖h x - h z‖ ≤ ε * ‖x - z‖ := fun x hx =>
    hS.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun y _ => (hhd y).hasFDerivWithinAt)
      (fun y hy => hε y hy) hzS hx
  -- `g x = f x - f'(z)(x - z) - ½ f''(z)(x - z)(x - z)`
  set g : X → ℝ := fun x => f x - f' z (x - z) - (1 / 2) * f'' z (x - z) (x - z) with hg
  have hgd : ∀ x, HasFDerivAt g (h x - h z) x := by
    intro x
    have hsub : HasFDerivAt (fun x : X => x - z) (ContinuousLinearMap.id ℝ X) x :=
      (hasFDerivAt_id x).sub_const z
    have h1 : HasFDerivAt (fun x => f' z (x - z)) (f' z) x := by
      have := (f' z).hasFDerivAt.comp x hsub
      rwa [ContinuousLinearMap.comp_id] at this
    have h2 := (f'' z).hasFDerivAt_of_bilinear hsub hsub
    have h3 := ((hf x).sub h1).sub (h2.const_mul (1 / 2))
    refine h3.congr_fderiv ?_
    ext v
    simp only [hh, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, sub_self, map_zero,
      ContinuousLinearMap.zero_apply, sub_zero, smul_eq_mul, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.id_apply]
    rw [hsymm v (x - z)]
    ring
  have hgb : ∀ x ∈ S, ‖h x - h z‖ ≤ ε * ‖Δ‖ := fun x hx =>
    (hhb x hx).trans (mul_le_mul_of_nonneg_left (by
      rw [← dist_eq_norm]; exact mem_closedBall.1 hx) hε0)
  have := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun y _ => (hgd y).hasFDerivWithinAt)
    hgb hzS hΔS
  simp only [hg, add_sub_cancel_left, sub_self, map_zero, ContinuousLinearMap.zero_apply,
    mul_zero, sub_zero, Real.norm_eq_abs] at this
  calc _ = |f (z + Δ) - f' z Δ - 1 / 2 * f'' z Δ Δ - f z| := by ring_nf
    _ ≤ ε * ‖Δ‖ * ‖Δ‖ := this
    _ = ε * ‖Δ‖ ^ 2 := by ring

/-- Pointwise splitting of the remainder: `ε ‖Δ‖²` near `z`, `C ‖Δ‖⁴ / δ²` far from `z`. -/
theorem taylor2_remainder_split {f : X → ℝ} {f' : X → X →L[ℝ] ℝ}
    {f'' : X → X →L[ℝ] X →L[ℝ] ℝ} (hf : ∀ x, HasFDerivAt f (f' x) x)
    (hf' : ∀ x, HasFDerivAt f' (f'' x) x) {C₂ : ℝ} (hC₂ : ∀ x, ‖f'' x‖ ≤ C₂) (z : X) {ε δ : ℝ}
    (hδ : 0 < δ) (hε : ∀ x ∈ closedBall z δ, ‖f'' x - f'' z‖ ≤ ε) (Δ : X) :
    |f (z + Δ) - f z - f' z Δ - (1 / 2) * f'' z Δ Δ| ≤
      ε * ‖Δ‖ ^ 2 + 2 * C₂ * ‖Δ‖ ^ 4 / δ ^ 2 := by
  have hC₂0 : 0 ≤ C₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hC₂ z)
  have hε0 : 0 ≤ ε :=
    (ContinuousLinearMap.opNorm_nonneg _).trans (hε z (mem_closedBall_self hδ.le))
  by_cases hΔ : ‖Δ‖ ≤ δ
  · refine (taylor2_remainder hf hf' z Δ fun x hx =>
      hε x (closedBall_subset_closedBall hΔ hx)).trans ?_
    have : 0 ≤ 2 * C₂ * ‖Δ‖ ^ 4 / δ ^ 2 := by positivity
    linarith
  · push_neg at hΔ
    have h1 := taylor2_remainder hf hf' z Δ (ε := 2 * C₂) fun x _ => by
      have h := norm_sub_le (f'' x) (f'' z)
      have hx := hC₂ x
      have hz := hC₂ z
      exact h.trans (by linarith)
    have h2 : ‖Δ‖ ^ 2 ≤ ‖Δ‖ ^ 4 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : δ ^ 2 ≤ ‖Δ‖ ^ 2 := pow_le_pow_left₀ hδ.le hΔ.le 2
      nlinarith [sq_nonneg ‖Δ‖]
    have h3 : 0 ≤ ε * ‖Δ‖ ^ 2 := by positivity
    calc _ ≤ 2 * C₂ * ‖Δ‖ ^ 2 := h1
      _ ≤ 2 * C₂ * (‖Δ‖ ^ 4 / δ ^ 2) := by gcongr
      _ ≤ ε * ‖Δ‖ ^ 2 + 2 * C₂ * ‖Δ‖ ^ 4 / δ ^ 2 := by rw [mul_div_assoc]; linarith

end TerminalFieldCoulomb.Prescribed
