module
public import KineticRiesz.Ext.ICMatrix.Basic
public import Mathlib.Analysis.Matrix.Order

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
open Matrix
open scoped MatrixOrder

local notation "β" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin n) ℝ)

lemma ic_matrix_apply (L : X →ₗ[ℝ] X) (i j : Fin n) :
    LinearMap.toMatrix β β L i j = L (EuclideanSpace.single j 1) i := by
  simp [LinearMap.toMatrix_apply]

lemma ic_matrix_gram (T : X ≃L[ℝ] X) :
    let M := LinearMap.toMatrix β β T.toLinearEquiv.toLinearMap
    icGram T = M * Mᵀ := by
  intro M
  ext i j
  simp only [icGram, Matrix.of_apply, M, Matrix.mul_apply, Matrix.transpose_apply,
    ic_matrix_apply]
  rfl

theorem ic_det (T : X ≃L[ℝ] X) : (icGram T).det = |LinearMap.det T.toLinearEquiv.toLinearMap| ^ 2 := by
  rw [ic_matrix_gram T, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix,
    sq_abs, pow_two]

theorem ic_det_adj (T : X ≃L[ℝ] X) :
    LinearMap.det (icAdj T).toLinearMap = LinearMap.det T.toLinearEquiv.toLinearMap := by
  have hm : LinearMap.toMatrix β β (icAdj T).toLinearMap =
      (LinearMap.toMatrix β β T.toLinearEquiv.toLinearMap)ᵀ := by
    ext i j
    rw [Matrix.transpose_apply, ic_matrix_apply, ic_matrix_apply]
    have hh := ContinuousLinearMap.adjoint_inner_left T.toContinuousLinearMap
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simpa [icAdj, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using hh
  rw [← LinearMap.det_toMatrix β, hm, Matrix.det_transpose, LinearMap.det_toMatrix]

lemma ic_factor_any {A : Mat} (hA : A.PosSemidef) : ∃ M : Mat, A = M * Mᵀ := by
  have ht : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (show (CFC.sqrt A)ᴴ = CFC.sqrt A from (CFC.sqrt_nonneg A).posSemidef.1)
  refine ⟨CFC.sqrt A, ?_⟩
  rw [ht, ← sq, CFC.sq_sqrt A hA.nonneg]

theorem ic_factor {A : Mat} (hA : A.PosSemidef) (hd : A.det ≠ 0) :
    ∃ T : X ≃L[ℝ] X, A = icGram T := by
  obtain ⟨M,hm⟩ := ic_factor_any hA
  let L := Matrix.toLin β β M
  have hL : LinearMap.det L ≠ 0 := by
    rw [hm,det_mul,det_transpose] at hd
    rw [show L = Matrix.toLin β β M by rfl, LinearMap.det_toLin]
    exact left_ne_zero_of_mul hd
  let T := (LinearMap.equivOfDetNeZero L hL).toContinuousLinearEquiv
  refine ⟨T, ?_⟩
  rw [ic_matrix_gram T]
  have he : LinearMap.toMatrix β β T.toLinearEquiv.toLinearMap = M :=
    LinearMap.toMatrix_toLin β β M
  rw [he,hm]

#print axioms ic_factor
#print axioms ic_det
#print axioms ic_det_adj
end KineticRiesz.Pro.IC
