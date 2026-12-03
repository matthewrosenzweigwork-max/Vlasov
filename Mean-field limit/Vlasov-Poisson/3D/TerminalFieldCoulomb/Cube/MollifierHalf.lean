import Mathlib
import TerminalFieldCoulomb.Cube.CubeMultiplier
import TerminalFieldCoulomb.Potential.Gradient

/-!
# A radial mollifier supported in `B_{1/2}` (A107(b))

The source takes `φ` smooth, radial, nonnegative, of unit mass and supported in `B_{1/2}`, and
sets `ψ = φ * φ` (the corresponding source passage, the corresponding source passage).  `exists_radialMollifier` (CubeMultiplier) supplies a radial
mollifier supported in `B_1`; its rescaling `φ_{1/2}(x) = 8 φ(2x)` is supported in `B_{1/2}`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

/-- **The `B_{1/2}` witness** (A107(b)): there is a radial mollifier `φ` with
`tsupport φ ⊆ closedBall 0 (1/2)`, namely `mollScale φ₁ (1/2)` for any radial mollifier `φ₁`. -/
theorem exists_radialMollifier_half :
    ∃ φ : Space → ℝ, IsRadialMollifier φ ∧ tsupport φ ⊆ closedBall (0 : Space) (1 / 2) := by
  obtain ⟨φ, hφ⟩ := exists_radialMollifier
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hts : tsupport (mollScale φ (1 / 2)) ⊆ closedBall (0 : Space) (1 / 2) :=
    closure_minimal (fun y hy => mem_closedBall_zero_iff.2
      (hφ.norm_le_of_mollScale_ne_zero h12 hy)) isClosed_closedBall
  exact ⟨mollScale φ (1 / 2),
    ⟨hφ.contDiff_mollScale _, fun x y h => hφ.mollScale_radial x y h, hφ.mollScale_nonneg h12,
      hφ.integral_mollScale h12, hts.trans (closedBall_subset_closedBall (by norm_num))⟩, hts⟩

end TerminalFieldCoulomb.Cube
