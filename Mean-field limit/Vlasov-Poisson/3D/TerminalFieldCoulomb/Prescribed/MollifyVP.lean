import Mathlib
import TerminalFieldCoulomb.Prescribed.MollifyC2
import TerminalFieldCoulomb.Prescribed.FlowMarginal

/-!
# Global derivative bounds for the mollified prescribed field (A6, input of `pres_backward_equation`)

The prescribed field of the source is the VP field `E = K * ρ_f`, time-clamped outside `[0, T]`
(`clampField 1 f T`, advisory A4). `vpField_mollify_C2` combines the reviewed
`vpField_isC1SpaceField` and `spaceMollify_isC2`: there are a spatial derivative `DE` and bounds
`M ≥ sup |E|`, `B ≥ sup |DE|` such that for **every** `C¹` compactly supported probability
mollifier `ρ` (in particular every `ρ_j`), `E_ρ = spaceMollify ρ E` is a `C¹` space field with
`|E_ρ| ≤ M`, `|D E_ρ| ≤ B` (uniform in `ρ`, the corresponding source passage "the bounds are unchanged for spatial
mollifications"), twice differentiable in space with jointly continuous second derivative
`spaceMollifyDeriv2 ρ DE` bounded by `B ∫ |Dρ|` (depends on `ρ`, i.e. on `j`: used only at fixed
`j`). These are exactly the field hypotheses of `pres_backward_equation`.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open TerminalFieldCoulomb.Glassey

/-- **Global bounds for the mollified VP field** (input to `pres_backward_equation`). -/
theorem vpField_mollify_C2 {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) :
    ∃ (DE : ℝ → Space → Space →L[ℝ] Space) (M B : ℝ), 0 ≤ M ∧ 0 ≤ B ∧
      IsC1SpaceField (clampField 1 f T) DE ∧ (∀ r x, ‖clampField 1 f T r x‖ ≤ M) ∧
      (∀ r x, ‖DE r x‖ ≤ B) ∧ (∀ r ∈ Icc 0 T, ∀ x, clampField 1 f T r x = coulombField f r x) ∧
      ∀ ρ : Space → ℝ, ContDiff ℝ 1 ρ → HasCompactSupport ρ → (∀ y, 0 ≤ ρ y) → ∫ y, ρ y = 1 →
        IsC1SpaceField (spaceMollify ρ (clampField 1 f T)) (spaceMollifyDeriv ρ DE) ∧
        (∀ r x, ‖spaceMollify ρ (clampField 1 f T) r x‖ ≤ M) ∧
        (∀ r x, ‖spaceMollifyDeriv ρ DE r x‖ ≤ B) ∧
        (∀ r x, HasFDerivAt (spaceMollifyDeriv ρ DE r) (spaceMollifyDeriv2 ρ DE r x) x) ∧
        Continuous (uncurry (spaceMollifyDeriv2 ρ DE)) ∧
        ∀ r x, ‖spaceMollifyDeriv2 ρ DE r x‖ ≤ B * ∫ t, ‖fderiv ℝ ρ t‖ := by
  obtain ⟨DE, hDE, ⟨B, hB0, hB⟩, ⟨M, hM0, hM⟩, heq⟩ := vpField_isC1SpaceField hT hf hfs
  exact ⟨DE, M, B, hM0, hB0, hDE, hM, hB, heq, fun ρ hρ hρc hρ0 hρ1 =>
    spaceMollify_isC2 hρ hρc hρ0 hρ1 hDE hM hB⟩

end TerminalFieldCoulomb.Prescribed
