module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Function
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

def icEllClosed (x : X) (r : ℝ) (T : X ≃L[ℝ] X) : Set X :=
  (fun z => x + r • T z) '' closedBall (0 : X) 1

theorem icEllClosed_compact (x : X) (r : ℝ) (T : X ≃L[ℝ] X) :
    IsCompact (icEllClosed x r T) :=
  (isCompact_closedBall (0 : X) 1).image (by fun_prop : Continuous (fun z => x + r • T z))

theorem icEllClosed_subset (x : X) {r m : ℝ} (hr : 0 < r) (T : X ≃L[ℝ] X)
    (hT : ‖T.toContinuousLinearMap‖ ≤ m) :
    icEllClosed x r T ⊆ closedBall x (r*m) := by
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  rw [mem_closedBall,dist_zero_right] at hz
  apply mul_le_mul_of_nonneg_left _ hr.le
  exact (T.toContinuousLinearMap.le_of_opNorm_le hT z).trans
    (mul_le_of_le_one_right ((norm_nonneg _).trans hT) hz)

theorem icEllClosed_contains (x : X) {r m : ℝ} (hr : 0 < r) (hm : 0 < m) (T : X ≃L[ℝ] X)
    (hT : ‖T.symm.toContinuousLinearMap‖ ≤ m) :
    closedBall x (r/m) ⊆ icEllClosed x r T := by
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  refine ⟨r⁻¹ • T.symm (y - x), ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_smul,Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr, mul_one]
    exact (T.symm.toContinuousLinearMap.le_of_opNorm_le hT _).trans
      (by rwa [mul_comm, ← le_div_iff₀ hm])
  · dsimp only; rw [map_smul,T.apply_symm_apply,smul_inv_smul₀ hr.ne']; abel

theorem icEllClosed_volume (x : X) (r : ℝ) (T : X ≃L[ℝ] X) :
    volume (icEllClosed x r T) = volume ((fun z => x + r • T z) '' ball (0 : X) 1) := by
  let L : X →ₗ[ℝ] X := r • T.toLinearEquiv.toLinearMap
  have hv (s : Set X) : volume ((fun z => x + r • T z) '' s) =
      ENNReal.ofReal |L.det| * volume s := by
    have e : (fun z => x + r • T z) '' s = (fun y => -x + y) ⁻¹' (L '' s) := by
      ext z
      simp only [mem_image, mem_preimage]
      refine exists_congr fun y => and_congr_right fun _ => ?_
      change x + L y = z ↔ L y = -x + z
      rw [neg_add_eq_sub, eq_sub_iff_add_eq, add_comm]
    rw [e,measure_preimage_add, Measure.addHaar_image_linearMap]
  rw [icEllClosed, hv, hv, Measure.addHaar_closedBall volume _ zero_le_one, one_pow,
    ENNReal.ofReal_one, one_mul]

theorem icEllClosed_doubling (x : X) {r m : ℝ} (hr : 0 < r) (hm : 0 < m) (T : X ≃L[ℝ] X)
    (hT : ‖T.symm.toContinuousLinearMap‖ ≤ m) :
    volume (closedBall x (3 * (r * m))) ≤
      ENNReal.ofReal ((3 * m * m) ^ Module.finrank ℝ X) *
      volume (icEllClosed x r T) := by
  refine le_trans ?_ (mul_le_mul_right (measure_mono (icEllClosed_contains x hr hm T hT)) _)
  rw [Measure.addHaar_closedBall volume _ (by positivity : 0 ≤ 3 * (r * m)),
      Measure.addHaar_closedBall volume _ (by positivity : 0 ≤ r/m),
      show 3 * (r*m) = (3*m*m)*(r/m) by field_simp, mul_pow,
      ENNReal.ofReal_mul (by positivity), mul_assoc]

#print axioms icEllClosed_doubling
end KineticRiesz.Pro.IC
