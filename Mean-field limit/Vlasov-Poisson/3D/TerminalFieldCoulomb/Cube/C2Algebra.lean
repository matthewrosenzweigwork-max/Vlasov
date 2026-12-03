import Mathlib
import TerminalFieldCoulomb.Hierarchy.FlowC2

/-!
# `C²` bounds for exponentials and products (auxiliary to `cube_smooth_regularity`, the corresponding source passage)

"Its first two derivatives are bounded at this fixed approximation by the chain rule": the path
weight `exp(-d I_ω)` and its product with the launch density are controlled in `C²` by the sup bounds
of the exponent and the factors. The second-derivative bounds go through the Lipschitz constant of
the first derivative, as in `contDiff_two_comp_bounds`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory

section C2Algebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A scalar function times a vector-valued function, both bounded and Lipschitz, is Lipschitz with
the product-rule constant. -/
theorem norm_smul_sub_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → ℝ} {H : X → F} {f0 H0 Lf LH : ℝ}
    (hLf0 : 0 ≤ Lf) (hf0 : ∀ z, |f z| ≤ f0) (hH0 : ∀ z, ‖H z‖ ≤ H0)
    (hLf : ∀ z z', |f z - f z'| ≤ Lf * ‖z - z'‖) (hLH : ∀ z z', ‖H z - H z'‖ ≤ LH * ‖z - z'‖)
    (z z' : X) : ‖f z • H z - f z' • H z'‖ ≤ (f0 * LH + Lf * H0) * ‖z - z'‖ := by
  have hf00 : 0 ≤ f0 := (abs_nonneg _).trans (hf0 z)
  have e : f z • H z - f z' • H z' = f z • (H z - H z') + (f z - f z') • H z' := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |f z| * ‖H z - H z'‖ ≤ f0 * (LH * ‖z - z'‖) :=
    mul_le_mul (hf0 z) (hLH z z') (norm_nonneg _) hf00
  have h2 : |f z - f z'| * ‖H z'‖ ≤ (Lf * ‖z - z'‖) * H0 :=
    mul_le_mul (hLf z z') (hH0 z') (norm_nonneg _) (mul_nonneg hLf0 (norm_nonneg _))
  nlinarith


/-- Derivative bound implies the Lipschitz estimate in norm form. -/
theorem norm_sub_le_of_hasFDerivAt_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X → F} {g' : X → X →L[ℝ] F} (h : ∀ x, HasFDerivAt g (g' x) x) {B : ℝ}
    (hB : ∀ x, ‖g' x‖ ≤ B) (hB0 : 0 ≤ B) (z z' : X) : ‖g z - g z'‖ ≤ B * ‖z - z'‖ := by
  have := (lipschitzWith_of_hasFDerivAt_bound h hB).dist_le_mul z z'
  rwa [Real.coe_toNNReal _ hB0, dist_eq_norm, dist_eq_norm] at this

/-- A map whose values differ by at most `K‖z - z'‖` has second-derivative bound `K`. -/
theorem norm_fderiv_le_of_norm_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : X → F} {K : ℝ} (hK : 0 ≤ K) (h : ∀ z z', ‖H z - H z'‖ ≤ K * ‖z - z'‖) (z : X) :
    ‖fderiv ℝ H z‖ ≤ K := by
  have hL : LipschitzWith (Real.toNNReal K) H := by
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]; exact h z z'
  have := norm_fderiv_le_of_lipschitz ℝ hL (x₀ := z)
  rwa [Real.coe_toNNReal _ hK] at this

/-- **`C²` bounds for `exp ∘ φ`.** -/
theorem contDiff_two_exp_bounds {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ) {M0 M1 M2 : ℝ}
    (h0 : ∀ z, |φ z| ≤ M0) (h1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ M1)
    (h2 : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M2) :
    ContDiff ℝ 2 (fun z => Real.exp (φ z)) ∧ (∀ z, |Real.exp (φ z)| ≤ Real.exp M0) ∧
      (∀ z, ‖fderiv ℝ (fun z => Real.exp (φ z)) z‖ ≤ Real.exp M0 * M1) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => Real.exp (φ z))) z‖ ≤
        Real.exp M0 * M2 + Real.exp M0 * M1 * M1 := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have hd1 : Differentiable ℝ (fderiv ℝ φ) := hφ1.differentiable (by norm_num)
  have hM1 : 0 ≤ M1 := (norm_nonneg _).trans (h1 0)
  have hM2 : 0 ≤ M2 := (ContinuousLinearMap.opNorm_nonneg _).trans (h2 0)
  have hE0 : 0 < Real.exp M0 := Real.exp_pos _
  have hexp : ∀ z, Real.exp (φ z) ≤ Real.exp M0 := fun z =>
    Real.exp_le_exp.2 ((le_abs_self _).trans (h0 z))
  have habs : ∀ z, |Real.exp (φ z)| ≤ Real.exp M0 := fun z => by
    rw [abs_of_pos (Real.exp_pos _)]; exact hexp z
  have fd : ∀ z, HasFDerivAt (fun z => Real.exp (φ z)) (Real.exp (φ z) • fderiv ℝ φ z) z :=
    fun z => (hd z).hasFDerivAt.exp
  have hb1 : ∀ z, ‖Real.exp (φ z) • fderiv ℝ φ z‖ ≤ Real.exp M0 * M1 := fun z => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (habs z) (h1 z) (norm_nonneg _) hE0.le
  have hfD : fderiv ℝ (fun z => Real.exp (φ z)) = fun z => Real.exp (φ z) • fderiv ℝ φ z :=
    funext fun z => (fd z).fderiv
  refine ⟨Real.contDiff_exp.comp hφ, habs, fun z => by rw [hfD]; exact hb1 z, fun z => ?_⟩
  rw [hfD]
  have hLf : ∀ z z', |Real.exp (φ z) - Real.exp (φ z')| ≤ (Real.exp M0 * M1) * ‖z - z'‖ := by
    intro z z'
    have := norm_sub_le_of_hasFDerivAt_bound (g := fun z => Real.exp (φ z)) fd hb1
      (by positivity) z z'
    simpa [Real.norm_eq_abs] using this
  have hLH : ∀ z z', ‖fderiv ℝ φ z - fderiv ℝ φ z'‖ ≤ M2 * ‖z - z'‖ :=
    norm_sub_le_of_hasFDerivAt_bound (fun z => (hd1 z).hasFDerivAt) h2 hM2
  refine norm_fderiv_le_of_norm_sub_le (by positivity) (fun z z' => ?_) z
  exact norm_smul_sub_smul_le (by positivity) habs h1 hLf hLH z z'

/-- **`C²` bounds for a product.** -/
theorem contDiff_two_mul_bounds {f g : X → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {f0 f1 f2 g0 g1 g2 : ℝ} (hf0 : ∀ z, |f z| ≤ f0) (hf1 : ∀ z, ‖fderiv ℝ f z‖ ≤ f1)
    (hf2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ f2) (hg0 : ∀ z, |g z| ≤ g0)
    (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ g1) (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ g2) :
    ContDiff ℝ 2 (fun z => f z * g z) ∧ (∀ z, |f z * g z| ≤ f0 * g0) ∧
      (∀ z, ‖fderiv ℝ (fun z => f z * g z) z‖ ≤ f0 * g1 + g0 * f1) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => f z * g z)) z‖ ≤
        (f0 * g2 + f1 * g1) + (g0 * f2 + g1 * f1) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf1' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hg1' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hfd1 : Differentiable ℝ (fderiv ℝ f) := hf1'.differentiable (by norm_num)
  have hgd1 : Differentiable ℝ (fderiv ℝ g) := hg1'.differentiable (by norm_num)
  have hF1 : 0 ≤ f1 := (norm_nonneg _).trans (hf1 0)
  have hF2 : 0 ≤ f2 := (ContinuousLinearMap.opNorm_nonneg _).trans (hf2 0)
  have hG1 : 0 ≤ g1 := (norm_nonneg _).trans (hg1 0)
  have hG2 : 0 ≤ g2 := (ContinuousLinearMap.opNorm_nonneg _).trans (hg2 0)
  have hF0 : 0 ≤ f0 := (abs_nonneg _).trans (hf0 0)
  have hG0 : 0 ≤ g0 := (abs_nonneg _).trans (hg0 0)
  have hD : fderiv ℝ (fun z => f z * g z) = fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    funext fun z => fderiv_mul (hfd z) (hgd z)
  have hLf : ∀ z z', |f z - f z'| ≤ f1 * ‖z - z'‖ := fun z z' => by
    simpa [Real.norm_eq_abs] using
      norm_sub_le_of_hasFDerivAt_bound (fun z => (hfd z).hasFDerivAt) hf1 hF1 z z'
  have hLg : ∀ z z', |g z - g z'| ≤ g1 * ‖z - z'‖ := fun z z' => by
    simpa [Real.norm_eq_abs] using
      norm_sub_le_of_hasFDerivAt_bound (fun z => (hgd z).hasFDerivAt) hg1 hG1 z z'
  have hLDf : ∀ z z', ‖fderiv ℝ f z - fderiv ℝ f z'‖ ≤ f2 * ‖z - z'‖ :=
    norm_sub_le_of_hasFDerivAt_bound (fun z => (hfd1 z).hasFDerivAt) hf2 hF2
  have hLDg : ∀ z z', ‖fderiv ℝ g z - fderiv ℝ g z'‖ ≤ g2 * ‖z - z'‖ :=
    norm_sub_le_of_hasFDerivAt_bound (fun z => (hgd1 z).hasFDerivAt) hg2 hG2
  refine ⟨hf.mul hg, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [abs_mul]; exact mul_le_mul (hf0 z) (hg0 z) (abs_nonneg _) hF0
  · rw [hD]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have a1 := mul_le_mul (hf0 z) (hg1 z) (norm_nonneg _) hF0
    have a2 := mul_le_mul (hg0 z) (hf1 z) (norm_nonneg _) hG0
    linarith
  · rw [hD]
    refine norm_fderiv_le_of_norm_sub_le (by positivity) (fun z z' => ?_) z
    have e1 := norm_smul_sub_smul_le hF1 hf0 hg1 hLf hLDg z z'
    have e2 := norm_smul_sub_smul_le hG1 hg0 hf1 hLg hLDf z z'
    have e : (f z • fderiv ℝ g z + g z • fderiv ℝ f z) - (f z' • fderiv ℝ g z' + g z' • fderiv ℝ f z')
        = (f z • fderiv ℝ g z - f z' • fderiv ℝ g z') +
          (g z • fderiv ℝ f z - g z' • fderiv ℝ f z') := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    nlinarith

end C2Algebra

end TerminalFieldCoulomb.Hierarchy
