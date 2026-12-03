import Mathlib
import TerminalFieldCoulomb.Cube.CubeLevelNormAll
import TerminalFieldCoulomb.Hierarchy.ZetaLimitMass

/-!
# The level-zero norm of the cube comparison (5c item ii5, steps 7 and 9; the corresponding source passage)

At level `k = 0` the retained weight is `P_0 = 1` and the carrier `Fin 0 → Phase1` is a point of
unit mass (`Hierarchy.levelNormQ_zero_eq`: `levelNormQ N G_p q G w 0 = |H_0|^q`, with
`H_0 = markedMarginalCast 0 N _ G w ∅` the level-zero mass `∫ G ∏_j w(z_j)`).

* `cube_levelNormQ_zero_rpow`: for `0 < q`, `levelNormQ N G_p q G w 0 ^ (1/q) = |H_0|` and `= H_0`
  when `H_0 ≥ 0` (step 9).
* `cubeExp_mono_of_le`: monotonicity of `B(s) ∝ e^{(C+1)s}` on `s ≤ t` (step 7).
-/

namespace TerminalFieldCoulomb.Cube

open Set MeasureTheory Filter
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence

theorem cube_levelNormQ_zero_rpow {N : ℕ} (Gp : Space → ℝ) {q : ℝ} (hq : 0 < q) (G : PS N → ℝ)
    (w : Phase1 → ℝ) :
    levelNormQ N Gp q G w 0 ^ (1 / q) =
      |markedMarginalCast 0 N (Nat.zero_add N) G w (fun j => isEmptyElim j)| := by
  rw [levelNormQ_zero_eq, ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.ne',
    Real.rpow_one]

theorem cube_levelNormQ_zero_rpow_of_nonneg {N : ℕ} (Gp : Space → ℝ) {q : ℝ} (hq : 0 < q)
    (G : PS N → ℝ) (w : Phase1 → ℝ)
    (hH : 0 ≤ markedMarginalCast 0 N (Nat.zero_add N) G w (fun j => isEmptyElim j)) :
    levelNormQ N Gp q G w 0 ^ (1 / q) =
      markedMarginalCast 0 N (Nat.zero_add N) G w (fun j => isEmptyElim j) := by
  rw [cube_levelNormQ_zero_rpow Gp hq, abs_of_nonneg hH]

theorem cubeExp_mono_of_le {C s t : ℝ} (hC : 0 ≤ C) (hst : s ≤ t) :
    Real.exp ((C + 1) * s) ≤ Real.exp ((C + 1) * t) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hst (by linarith))

end TerminalFieldCoulomb.Cube
