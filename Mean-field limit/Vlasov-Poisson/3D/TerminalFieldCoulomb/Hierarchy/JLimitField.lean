import Mathlib
import TerminalFieldCoulomb.Hierarchy.ApproxField

/-!
# Field inputs of the `j`-level systems (`hier_j_limit`; the corresponding source passage, the corresponding source passage, the corresponding source passage)

`spaceMollify_seq_inputs`: for `E_j = spaceMollify (ρ j) E` (`ρ` a mollifier sequence, `E` a
`C¹` field with `‖E‖ ≤ M`, `‖DE‖ ≤ B`) all field hypotheses of `lem_comparison_GL_full_unif` at
level `j` (`IsC1SpaceField`, `‖E_j‖ ≤ M`, `D²E_j` existing, continuous, bounded), a `j`-uniform
Lipschitz constant `B`, and `E_j → E` uniformly.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Glassey
open scoped NNReal

/-- **Field inputs of the `j`-level systems** (the corresponding source passage, the corresponding source passage, the corresponding source passage): for a mollifier sequence `ρ` and
a `C¹` space field `E` with `‖E‖ ≤ M`, `‖DE‖ ≤ B`, every `E_j = spaceMollify (ρ j) E` is a `C¹`
space field with `‖E_j‖ ≤ M`, `‖DE_j‖ ≤ B`, twice differentiable in space with jointly continuous
bounded second derivative (bound depending on `j`), `E_j(t, ·)` is `B`-Lipschitz for all `j, t`,
and `E_j → E` uniformly on `ℝ × ℝ³`. -/
theorem spaceMollify_seq_inputs {ρ : ℕ → Space → ℝ} (hρ : IsMollifierSeq ρ)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) :
    (∀ j, IsC1SpaceField (spaceMollify (ρ j) E) (spaceMollifyDeriv (ρ j) DE) ∧
      (∀ r x, ‖spaceMollify (ρ j) E r x‖ ≤ M) ∧ (∀ r x, ‖spaceMollifyDeriv (ρ j) DE r x‖ ≤ B) ∧
      (∀ r x, HasFDerivAt (spaceMollifyDeriv (ρ j) DE r) (spaceMollifyDeriv2 (ρ j) DE r x) x) ∧
      Continuous (uncurry (spaceMollifyDeriv2 (ρ j) DE)) ∧
      ∀ r x, ‖spaceMollifyDeriv2 (ρ j) DE r x‖ ≤ B * ∫ t, ‖fderiv ℝ (ρ j) t‖) ∧
    (∀ j t, LipschitzWith (Real.toNNReal B) (spaceMollify (ρ j) E t)) ∧
    TendstoUniformly (fun j (p : ℝ × Space) => spaceMollify (ρ j) E p.1 p.2) (uncurry E)
      atTop := by
  have hj : ∀ j, _ := fun j => spaceMollify_isC2 (hρ.contDiff j) (hρ.hasCompactSupport j)
    (hρ.nonneg j) (hρ.integral_eq_one j) hE hM hB
  refine ⟨hj, fun j t => ?_, ?_⟩
  · obtain ⟨h1, -, h3, -⟩ := hj j
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (h1.hasFDerivAt t y).hasFDerivWithinAt)
      (fun y _ => (h3 t y).trans (Real.le_coe_toNNReal B)) trivial trivial
  · have hEc : ∀ r, Continuous (E r) := fun r =>
      hE.continuous.comp (continuous_const.prodMk continuous_id)
    have hlip : ∀ r x x', ‖E r x - E r x'‖ ≤ B * ‖x - x'‖ :=
      fun r x x' => convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y _ => (hE.hasFDerivAt r y).hasFDerivWithinAt) (fun y _ => hB r y) trivial trivial
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
    have hucE : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ (univ : Set ℝ), ∀ x x', dist x x' < δ →
        ‖E r x - E r x'‖ < ε := by
      intro ε hε
      refine ⟨ε / (B + 1), by positivity, fun r _ x x' hxx' => ?_⟩
      rw [dist_eq_norm] at hxx'
      calc _ ≤ B * ‖x - x'‖ := hlip r x x'
        _ ≤ (B + 1) * ‖x - x'‖ := by nlinarith [norm_nonneg (x - x')]
        _ < (B + 1) * (ε / (B + 1)) := by gcongr
        _ = ε := by field_simp
    rw [← tendstoUniformlyOn_univ, ← univ_prod_univ]
    exact tendstoUniformlyOn_mollify hρ hEc hucE

end TerminalFieldCoulomb.Hierarchy
