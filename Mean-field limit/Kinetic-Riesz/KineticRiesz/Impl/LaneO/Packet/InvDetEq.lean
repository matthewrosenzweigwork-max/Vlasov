module

public import KineticRiesz.Frozen.Shared.Phase
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Lane O checked helper: lem:packet S-E3 node `inv_det_eq`
Author: worker-O (Claude Sonnet 5.5), 2026-12-16. Differentiating `Φ (ξ, W (ξ, y)) = y` in `y` gives
`D_wΦ (ξ, W (ξ, y)) ∘ ∂_y W (ξ, y) = 1`, hence `det D_wΦ (ξ, W (ξ, y)) · det (∂_y W (ξ, y)) = 1` and, when the determinant is positive,
`g / |det D_wΦ (ξ, W (ξ, y))| = g · det (∂_y W (ξ, y))`. This replaces the quotient in the density formula (eq:Yrho) by a polynomial in the first
derivatives of `W`, so no lower bound on the determinant is needed in S-E3. `∂_y W := (D W) ∘ inr`. Mathlib + frozen `Phase`/`Pos` only. No frozen statement. -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open KineticRiesz

variable {d : ℕ}

/-- `D_wΦ (ξ, W (ξ, y)) ∘ ∂_y W (ξ, y) = id`. -/
theorem fderiv_comp_fderiv_eq_id {Φ W : Phase d → Pos d} (hΦ : Differentiable ℝ Φ) (hW : Differentiable ℝ W)
    (hr : ∀ ξ y : Pos d, Φ (ξ, W (ξ, y)) = y) (ξ y : Pos d) :
    (fderiv ℝ (fun w' => Φ (ξ, w')) (W (ξ, y))).comp
        ((fderiv ℝ W (ξ, y)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) =
      ContinuousLinearMap.id ℝ (Pos d) := by
  have hJ : HasFDerivAt (fun w' => Φ (ξ, w'))
      ((fderiv ℝ Φ (ξ, W (ξ, y))).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) (W (ξ, y)) :=
    (hΦ (ξ, W (ξ, y))).hasFDerivAt.comp (W (ξ, y)) (hasFDerivAt_prodMk_right ξ (W (ξ, y)))
  have hM : HasFDerivAt (fun y' => W (ξ, y'))
      ((fderiv ℝ W (ξ, y)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) y :=
    (hW (ξ, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right ξ y)
  have hc := hJ.comp y hM
  have hid : (fun y' => Φ (ξ, W (ξ, y'))) = id := funext fun y' => hr ξ y'
  have hc' : HasFDerivAt (fun y' : Pos d => y') (ContinuousLinearMap.id ℝ (Pos d)) y := hasFDerivAt_id y
  rw [hJ.fderiv]
  have h2 : HasFDerivAt (fun y' => Φ (ξ, W (ξ, y')))
      (((fderiv ℝ Φ (ξ, W (ξ, y))).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).comp
        ((fderiv ℝ W (ξ, y)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d)))) y := hc
  rw [hid] at h2
  exact h2.unique hc'

/-- `det D_wΦ (ξ, W (ξ, y)) · det ∂_y W (ξ, y) = 1`. -/
theorem det_mul_det_eq_one {Φ W : Phase d → Pos d} (hΦ : Differentiable ℝ Φ) (hW : Differentiable ℝ W)
    (hr : ∀ ξ y : Pos d, Φ (ξ, W (ξ, y)) = y) (ξ y : Pos d) :
    (fderiv ℝ (fun w' => Φ (ξ, w')) (W (ξ, y))).det *
      ((fderiv ℝ W (ξ, y)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).det = 1 := by
  have h := congrArg ContinuousLinearMap.det (fderiv_comp_fderiv_eq_id hΦ hW hr ξ y)
  have hcomp : ∀ A B : Pos d →L[ℝ] Pos d, (A.comp B).det = A.det * B.det := fun A B => by
    simp only [ContinuousLinearMap.det]
    exact LinearMap.det_comp _ _
  rw [hcomp] at h
  simpa [ContinuousLinearMap.det] using h

/-- The integrand of the density formula, with the absolute value dropped (`det D_wΦ > 0`) and the quotient replaced by the
determinant of `∂_y W`. -/
theorem div_abs_det_eq {Φ W : Phase d → Pos d} (hΦ : Differentiable ℝ Φ) (hW : Differentiable ℝ W)
    (hr : ∀ ξ y : Pos d, Φ (ξ, W (ξ, y)) = y) (ξ y : Pos d)
    (hpos : 0 < (fderiv ℝ (fun w' => Φ (ξ, w')) (W (ξ, y))).det) (g : ℝ) :
    g / |(fderiv ℝ (fun w' => Φ (ξ, w')) (W (ξ, y))).det| =
      g * ((fderiv ℝ W (ξ, y)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))).det := by
  have h := det_mul_det_eq_one hΦ hW hr ξ y
  rw [abs_of_pos hpos, div_eq_mul_inv]
  congr 1
  exact (eq_inv_of_mul_eq_one_right h).symm

end KineticRiesz.Impl.LaneO.Packet
end
