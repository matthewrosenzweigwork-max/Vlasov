module
public import KineticRiesz.Ext.ICMatrix.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

/-- The physical window carries the Jacobian of the map used to localize the dual test. -/
theorem ic_change (x : X) {r : ℝ} (hr : 0 < r) (T : X ≃L[ℝ] X) (g : X → ℝ) :
    (∫ y in (fun z => x + r • T z) '' ball (0 : X) 1, g y) =
      |LinearMap.det T.toLinearEquiv.toLinearMap| * r^n *
        ∫ z in ball (0:X) 1, g (x + r • T z) := by
  let L := r • T.toContinuousLinearMap
  have hd (z : X) : HasFDerivAt (fun w => x + r • T w) L z :=
    (L.hasFDerivAt).const_add x
  have hin : Function.Injective (fun w => x + r • T w) := by
    intro w w' e
    exact T.injective (smul_right_injective X hr.ne' (add_left_cancel e))
  have hJ : |L.det| = |LinearMap.det T.toLinearEquiv.toLinearMap| * r^n := by
    change |LinearMap.det (r • T.toLinearEquiv.toLinearMap)| = _
    rw [LinearMap.det_smul,abs_mul,abs_pow,abs_of_pos hr,finrank_euclideanSpace_fin,mul_comm]
  rw [integral_image_eq_integral_abs_det_fderiv_smul (f' := fun _ => L) volume measurableSet_ball
    (fun z _ => (hd z).hasFDerivWithinAt) hin.injOn]
  simp_rw [hJ, smul_eq_mul]
  exact integral_const_mul _ _

theorem ic_volume (x : X) {r : ℝ} (hr : 0 < r) (T : X ≃L[ℝ] X) :
    volume.real ((fun z => x + r • T z) '' ball (0 : X) 1) =
      |LinearMap.det T.toLinearEquiv.toLinearMap| * r^n * volume.real (ball (0 : X) 1) := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using ic_change x hr T (fun _ => 1)

#print axioms ic_change
#print axioms ic_volume
end KineticRiesz.Pro.IC
