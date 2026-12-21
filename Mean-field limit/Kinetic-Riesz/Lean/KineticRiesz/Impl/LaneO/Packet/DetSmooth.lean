module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Lane O checked helper: lem:packet S-E3 node `contDiff_det_euclid`
Author: worker-O (Claude Sonnet 5.5), 2026-12-15. The determinant of an endomorphism of `Pos d = EuclideanSpace ℝ (Fin d)` is `C^∞`
(Leibniz formula in the standard basis; each matrix entry is a continuous linear functional of the operator). Needed by S-E3: the derivative
bounds of `det (∂_y W)` (equivalently `1 / det D_wΦ (ξ, W)`) go through Faà di Bruno with this `g = det`. Mathlib only. No frozen statement. -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

/-- The determinant of an endomorphism of a Euclidean space is a smooth (polynomial) function. -/
theorem contDiff_det_euclid (d : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => f.det) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hent : ∀ i j : Fin d, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        LinearMap.toMatrix b b (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) i j) := by
    intro i j
    have : (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        LinearMap.toMatrix b b (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) i j) =
        fun f => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          (f (EuclideanSpace.single j (1 : ℝ))) := by
      funext f
      simp [LinearMap.toMatrix_apply, b]
    rw [this]
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single j (1 : ℝ))).contDiff)
  have hdet : (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => f.det) =
      fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (LinearMap.toMatrix b b (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))).det := by
    funext f
    rw [LinearMap.det_toMatrix]
  rw [hdet]
  simp_rw [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ?_
  refine ContDiff.const_smul _ ?_
  exact contDiff_prod fun i _ => hent _ _
end KineticRiesz.Impl.LaneO.Packet
end
