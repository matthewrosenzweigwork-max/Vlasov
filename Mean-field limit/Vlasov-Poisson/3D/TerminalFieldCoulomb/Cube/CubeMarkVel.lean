import Mathlib
import TerminalFieldCoulomb.Cube.CubeExpMark
import TerminalFieldCoulomb.Cube.CubeExpMarkedEq
import TerminalFieldCoulomb.Cube.CubeLqFamily
import TerminalFieldCoulomb.Hierarchy.RecExpMoment

/-!
# Velocity derivative of the cube exponential mark (5c item i7, items 2--5; the corresponding source passage--the corresponding source passage)

* `velDerivNorm_cubeExpMark`: `|∇_u w| = |d| w |∇_u g|` for `w = e^{d(g-m)}` (item 3).
* `velDerivNorm_le_of_vel_bound`: the operator norm of the velocity derivative from the
  componentwise bound `hGv` (items 2, 5).
* `sum_sq_fderiv_velUnit1`: `∑_c (∂_{v_c} F)² = |∇_u F|²` (item 4).
* `lintegral_rpow_mul_le_of_le`: `L^p(σ)` transfer of a pointwise bound by a multiple of a
  `velGrad`-power (item 6, used for `D` and `D_S`).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed

/-- `|∇_u (e^{d(g-m)})| = |d| e^{d(g-m)} |∇_u g|`. -/
theorem velDerivNorm_cubeExpMark {g : ℝ → Phase1 → ℝ} {T d m0 : ℝ} (hg : HRS.IsC12On T univ g)
    {u : ℝ} (hu : u ∈ Icc 0 T) (z : Phase1) :
    velDerivNorm (cubeExpMark d m0 g u) z =
      |d| * cubeExpMark d m0 g u z * velDerivNorm (g u) z := by
  unfold velDerivNorm
  rw [fderiv_cubeExpMark hg hu z, ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_pos (show 0 < cubeExpMark d m0 g u z from Real.exp_pos _)]

/-- `|∇_u F| ≤ G_v` from the componentwise bound. -/
theorem velDerivNorm_le_of_vel_bound {F : Phase1 → ℝ} {z : Phase1} {Gv : ℝ} (hGv0 : 0 ≤ Gv)
    (h : ∀ c : Space, |fderiv ℝ F z ((0 : Space), c)| ≤ Gv * ‖c‖) : velDerivNorm F z ≤ Gv := by
  unfold velDerivNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hGv0 fun c => ?_
  rw [Real.norm_eq_abs]
  exact h c

/-- `∑_c (∂_{v_c} F)² = |∇_u F|²`. -/
theorem sum_sq_fderiv_velUnit1 (F : Phase1 → ℝ) (z : Phase1) :
    ∑ c : Fin 3, (fderiv ℝ F z (velUnit1 c)) ^ 2 = velDerivNorm F z ^ 2 := by
  rw [← norm_velGradVec, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := inner_velGradVec F z (EuclideanSpace.single c (1 : ℝ))
  simp only [velUnit1]
  rw [← h]
  simp [EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs]

/-- `L^p(σ)` transfer: if `0 ≤ A ≤ K · Y` pointwise and `‖Y‖_{L^p(σ)} ≤ B`, then
`∫ A^p σ ≤ (K B)^p`. -/
theorem lintegral_rpow_mul_le_of_le {p K B : ℝ} (hp : 0 < p) (hK : 0 ≤ K) {A Y : Phase → ℝ}
    (hY : ∀ z, 0 ≤ Y z) (hAY : ∀ z, A z ≤ K * Y z)
    (h : (∫⁻ z, ENNReal.ofReal (Y z ^ p * presWeight z)) ^ (1 / p) ≤ ENNReal.ofReal B) :
    ∫⁻ z, ENNReal.ofReal (A z) ^ p * ENNReal.ofReal (presWeight z) ≤ ENNReal.ofReal (K * B) ^ p := by
  have hI : (∫⁻ z, ENNReal.ofReal (Y z ^ p * presWeight z)) ≤ ENNReal.ofReal B ^ p := by
    have := ENNReal.rpow_le_rpow h hp.le
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at this
  have h1 : ∀ z, ENNReal.ofReal (A z) ^ p * ENNReal.ofReal (presWeight z) ≤
      ENNReal.ofReal K ^ p * ENNReal.ofReal (Y z ^ p * presWeight z) := fun z => by
    have hσ : 0 ≤ presWeight z := by unfold presWeight; positivity
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hY z) _), ← ENNReal.ofReal_rpow_of_nonneg (hY z) hp.le,
      ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul hK]
    gcongr
    exact hAY z
  calc ∫⁻ z, ENNReal.ofReal (A z) ^ p * ENNReal.ofReal (presWeight z)
      ≤ ∫⁻ z, ENNReal.ofReal K ^ p * ENNReal.ofReal (Y z ^ p * presWeight z) := lintegral_mono h1
    _ = ENNReal.ofReal K ^ p * ∫⁻ z, ENNReal.ofReal (Y z ^ p * presWeight z) :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal K ^ p * ENNReal.ofReal B ^ p := by gcongr
    _ = ENNReal.ofReal (K * B) ^ p := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        rcases le_or_gt 0 B with hB | hB
        · rw [ENNReal.ofReal_mul hK]
        · have hb0 : ENNReal.ofReal B = 0 := ENNReal.ofReal_of_nonpos hB.le
          rw [hb0, mul_zero, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hK hB.le)]

end TerminalFieldCoulomb.Cube
