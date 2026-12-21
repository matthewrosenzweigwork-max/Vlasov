module
public import KineticRiesz.Ext.ICProof.Statement
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Matrix.PosDef

/-! Entrywise regularization of an integrable positive semidefinite matrix.
No assumption on the pointwise divergence is used here. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped Matrix Convolution ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

def smoothMat (φ : ContDiffBump (0:X)) (A : X → Mat) (x : X) : Mat :=
  Matrix.of fun i j => (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun y => A y i j)) x

variable {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))

theorem smoothMat_eq (x : X) (i j : Fin n) :
    smoothMat φ A x i j = ∫ y, φ.normed volume y * A (x-y) i j := rfl

theorem cell_int (ha : ∀ i j, Integrable fun y => A y i j) (x : X) (i j : Fin n) :
    Integrable (fun y => φ.normed volume y * A (x-y) i j) :=
  φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed
    (ha i j).locallyIntegrable x

theorem smoothMat_cont (ha : ∀ i j, Integrable fun y => A y i j) :
    Continuous (smoothMat φ A) := by
  apply continuous_matrix
  intro i j
  exact φ.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
    φ.continuous_normed (ha i j).locallyIntegrable

theorem smoothMat_psd (ha : ∀ i j, Integrable fun y => A y i j)
    (hp : ∀ y, (A y).PosSemidef) (x : X) : (smoothMat φ A x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · change (smoothMat φ A x)ᴴ = _
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, smoothMat_eq, smoothMat_eq]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have he := (hp (x-y)).isHermitian.apply i j
    simpa using congrArg (fun z => φ.normed volume y * z) he
  · intro v
    have h (i j : Fin n) :
        Integrable (fun y => star (v i) * ((φ.normed volume y * A (x-y) i j) * v j)) :=
      ((cell_int φ ha x i j).mul_const _).const_mul _
    have e : star v ⬝ᵥ (smoothMat φ A x).mulVec v =
        ∫ y, φ.normed volume y * (star v ⬝ᵥ (A (x-y)).mulVec v) := by
      simp only [Matrix.mulVec,dotProduct,Pi.star_apply,smoothMat_eq,Finset.mul_sum]
      simp_rw [show ∀ y i j, φ.normed volume y * (star (v i) * (A (x-y) i j * v j)) =
        star (v i) * ((φ.normed volume y * A (x-y) i j) * v j) from
          fun _ _ _ => by ring]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => h i j)]
      simp only [integral_const_mul,integral_mul_const]
    rw [e]
    exact integral_nonneg fun y => mul_nonneg (φ.nonneg_normed y)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hp (x-y))).2 v)

open scoped Pointwise in
theorem smoothMat_compact (hc : HasCompactSupport A) :
    HasCompactSupport (smoothMat φ A) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((φ.hasCompactSupport_normed (μ:=volume)).isCompact.add hc.isCompact)
  intro x hx
  by_contra hout
  refine hx ?_
  ext i j
  rw [smoothMat_eq]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : φ.normed volume y = 0
  · simp [hy]
  have hv : A (x-y) = 0 := by
    by_contra h
    exact hout ⟨y,subset_tsupport _ hy,x-y,subset_tsupport _ h,by abel⟩
  simp [hv]

#print axioms smoothMat_psd
#print axioms smoothMat_cont
#print axioms smoothMat_compact
end KineticRiesz.Pro.IC
