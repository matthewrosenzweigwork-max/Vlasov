module
public import KineticRiesz.Ext.ICMatrix.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

def icPull (x : X) (r : ℝ) (T : X ≃L[ℝ] X) (F : X → X) (z : X) : X :=
  icAdj T (F (x + r • T z))

theorem icPull_contDiff (x : X) (r : ℝ) (T : X ≃L[ℝ] X) {F : X → X}
    (hF : ContDiff ℝ 1 F) : ContDiff ℝ 1 (icPull x r T F) := by
  unfold icPull
  exact (icAdj T).contDiff.comp
    (hF.comp (contDiff_const.add (T.toContinuousLinearMap.contDiff.const_smul r)))

theorem icPull_diag (x : X) (r : ℝ) (T : X ≃L[ℝ] X) {F : X → X}
    (hF : ContDiff ℝ 1 F) (z : X) (i : Fin n) :
    fderiv ℝ (fun y => icPull x r T F y i) z (EuclideanSpace.single i 1) =
      r * inner ℝ (fderiv ℝ F (x + r • T z) (T (EuclideanSpace.single i 1)))
        (T (EuclideanSpace.single i 1)) := by
  let e : X := EuclideanSpace.single i 1
  have hd : HasFDerivAt (fun w => x + r • T w) (r • T.toContinuousLinearMap) z :=
    ((r • T.toContinuousLinearMap).hasFDerivAt).const_add x
  have hh := (icAdj T).hasFDerivAt.comp z
    (((hF.differentiable one_ne_zero) (x + r • T z)).hasFDerivAt.comp z hd)
  have hhh := (EuclideanSpace.proj i : X →L[ℝ] ℝ).hasFDerivAt.comp z hh
  refine (DFunLike.congr_fun hhh.fderiv e).trans ?_
  change icAdj T (fderiv ℝ F (x + r • T z) (r • T e)) i = _
  rw [map_smul, map_smul]
  have he := ContinuousLinearMap.adjoint_inner_left T.toContinuousLinearMap e
    (fderiv ℝ F (x + r • T z) (T e))
  exact congrArg (r * ·) (by simpa [icAdj,e,EuclideanSpace.inner_single_right] using he)

theorem icPull_contact (x : X) {r : ℝ} (hr : 0 < r) (T : X ≃L[ℝ] X) {F : X → X}
    (p : X) {ε : ℝ} (hp : ∀ y, inner ℝ p (y-x) - ε ≤ inner ℝ (F y) (y-x))
    (z : X) : inner ℝ (icAdj T p) z - ε / r ≤ inner ℝ (icPull x r T F z) z := by
  have h := hp (x + r • T z)
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_smul_right] at h
  unfold icPull icAdj
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [mul_sub,mul_div_cancel₀ _ hr.ne']
  exact h

#print axioms icPull_contDiff
#print axioms icPull_diag
#print axioms icPull_contact
end KineticRiesz.Pro.IC
