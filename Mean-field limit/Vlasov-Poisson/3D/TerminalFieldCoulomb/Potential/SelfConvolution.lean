import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.NewtonFormula

/-! The source setting (manuscript the corresponding source passage): `φ` a smooth radial probability density supported in
`B_{1/2}` and `ψ = φ * φ` is a smooth radial probability density supported in `B₁`, i.e. an
`IsRadialMollifier`. -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric Convolution
open scoped RealInnerProductSpace
open scoped ENNReal ContDiff

/-- `φ * φ` for a smooth radial probability density `φ` supported in `B_{1/2}`. -/
noncomputable def selfConv (φ : Space → ℝ) : Space → ℝ :=
  convolution φ φ (ContinuousLinearMap.mul ℝ ℝ) volume

theorem selfConv_apply (φ : Space → ℝ) (x : Space) : selfConv φ x = ∫ y, φ y * φ (x - y) := by
  simp [selfConv, convolution]

/-- Hypotheses on `φ`: smooth, radial, nonnegative, integral one, support in `B_{1/2}`. -/
theorem isRadialMollifier_selfConv {φ : Space → ℝ} (hs : ContDiff ℝ ∞ φ)
    (hr : ∀ x y : Space, ‖x‖ = ‖y‖ → φ x = φ y) (hn : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1)
    (hsupp : tsupport φ ⊆ closedBall (0 : Space) (1 / 2)) :
    IsRadialMollifier (selfConv φ) := by
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) (1 / 2))
      (fun y hy => hsupp (subset_tsupport _ hy))
  have hint : Integrable φ := hs.continuous.integrable_of_hasCompactSupport hcs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hcs.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) (n := ⊤) hs
      hs.continuous.locallyIntegrable
  · intro x y hxy
    let T : Space ≃ₗᵢ[ℝ] Space := Submodule.reflection (ℝ ∙ (x - y))ᗮ
    have hT : T x = y := Submodule.reflection_sub hxy
    have hmp : MeasurePreserving T volume volume := T.measurePreserving
    have hemb : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
    have key := hmp.integral_comp hemb (fun z => φ z * φ (T x - z))
    rw [← hT, selfConv_apply, selfConv_apply, ← key]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
    simp only
    rw [hr (T w) w (T.norm_map w), hr (T x - T w) (x - w) (by rw [← T.map_sub, T.norm_map])]
  · intro x
    rw [selfConv_apply]
    exact integral_nonneg (fun y => mul_nonneg (hn y) (hn _))
  · have := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hint hint
    simpa [selfConv, h1] using this
  · refine closure_minimal ?_ isClosed_closedBall
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) hz
    have ha' := hsupp (subset_tsupport _ ha)
    have hb' := hsupp (subset_tsupport _ hb)
    rw [mem_closedBall_zero_iff] at ha' hb' ⊢
    calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
      _ ≤ 1 := by linarith

end TerminalFieldCoulomb.Potential
