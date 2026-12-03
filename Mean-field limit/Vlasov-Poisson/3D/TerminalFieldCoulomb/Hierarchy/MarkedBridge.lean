import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarkedZero
import TerminalFieldCoulomb.Prescribed.PresDuhamelMol

/-!
# Bridge from the prescribed test `w` to the mark of `eq:zero` (advisory A36)

At `s = t` the transition operator is the identity, so the normalized test
`testW … d t t (phase y v)` equals `expMark χ a x ℓ d Z (y, v) = Z⁻¹ exp(d K_a^ℓ(x − y))`,
the mark of `marked_zero` (identification of `Phase` with `Phase1 = Space × Space`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

/-- `testW … t t (phase y v) = expMark χ a x ℓ d (testZ …) (y, v)` (the corresponding source passage, the corresponding source passage). -/
theorem testW_self_eq_expMark {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Bm : ℝ≥0 → Ω → Space} (hB : IsBrownian3 P Bm) (ν : ℝ)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) (f₀ : Phase → ℝ) (ψ : Space → ℝ) (a : ℝ)
    (x : Space) (ℓ : Fin 3) (d t : ℝ) (y v : Space) :
    testW P Bm ν E f₀ ψ a x ℓ d t t (phase y v) =
      expMark ψ a x ℓ d (testZ P Bm ν E f₀ ψ a x ℓ d t) (y, v) := by
  unfold testW
  rw [presTransition_self hB ν hE]
  unfold expMark testH
  simp [Phase.pos, phase, div_eq_inv_mul]

end TerminalFieldCoulomb.Hierarchy


