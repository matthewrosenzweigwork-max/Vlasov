module

public import KineticRiesz.Impl.LaneN.Packet.Section0b
public import KineticRiesz.Impl.LaneO.Packet.DetSmooth
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open KineticRiesz KineticRiesz.Impl.LaneN.Packet

variable {d : ℕ}

/-- The matrix of an endomorphism of `Pos d` in the standard basis. -/
noncomputable abbrev matOf (d : ℕ) (f : Pos d →L[ℝ] Pos d) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (f : Pos d →ₗ[ℝ] Pos d)

theorem matOf_apply (f : Pos d →L[ℝ] Pos d) (i j : Fin d) : matOf d f i j = inner ℝ (eV i) (f (eV j)) := by
  simp only [matOf, LinearMap.toMatrix_apply, eV]
  rw [EuclideanSpace.inner_single_left]
  simp

theorem matOf_mul (f g : Pos d →L[ℝ] Pos d) : matOf d (f * g) = matOf d f * matOf d g := by
  simp only [matOf]
  rw [← LinearMap.toMatrix_mul]
  rfl

theorem matOf_one : matOf d (1 : Pos d →L[ℝ] Pos d) = 1 := by
  simp [matOf]

theorem det_eq_matOf (f : Pos d →L[ℝ] Pos d) : f.det = (matOf d f).det := by
  simp only [matOf, ContinuousLinearMap.det]
  rw [LinearMap.det_toMatrix]

theorem inner_mul_apply (X Y : Pos d →L[ℝ] Pos d) (a b : Fin d) :
    inner ℝ (eV a) ((X * Y) (eV b)) = ∑ c : Fin d, inner ℝ (eV a) (X (eV c)) * inner ℝ (eV c) (Y (eV b)) := by
  rw [← matOf_apply, matOf_mul, Matrix.mul_apply]
  simp [matOf_apply]

theorem matOf_add (f g : Pos d →L[ℝ] Pos d) : matOf d (f + g) = matOf d f + matOf d g := by
  simp only [matOf]
  rw [← map_add]
  rfl

theorem matOf_smul (t : ℝ) (f : Pos d →L[ℝ] Pos d) : matOf d (t • f) = t • matOf d f := by
  simp only [matOf]
  rw [← map_smul]
  rfl

/-- Jacobi's formula along a line: `d/dt det (A + t H) |_{t=0} = det A · tr (A⁻¹ H)` (`A` invertible), `tr` written in coordinates. -/
theorem hasDerivAt_det_add_smul (A H : Pos d →L[ℝ] Pos d) (hA : IsUnit A) :
    HasDerivAt (fun t : ℝ => (A + t • H).det)
      (A.det * ∑ e : Fin d, ∑ c : Fin d, inner ℝ (eV e) (Ring.inverse A (eV c)) * inner ℝ (eV c) (H (eV e))) 0 := by
  obtain ⟨u, rfl⟩ := hA
  rw [Ring.inverse_unit]
  set M : Pos d →L[ℝ] Pos d := ↑u⁻¹ * H with hM
  have hfac : ∀ t : ℝ, ((u : Pos d →L[ℝ] Pos d) + t • H) = (u : Pos d →L[ℝ] Pos d) * (1 + t • M) := by
    intro t
    have hu : ∀ y : Pos d, (u : Pos d →L[ℝ] Pos d) ((↑u⁻¹ : Pos d →L[ℝ] Pos d) y) = y := fun y => by
      exact congrArg (fun f : Pos d →L[ℝ] Pos d => f y) (Units.mul_inv u)
    ext x
    simp [hM, hu]
  have hdet : ∀ t : ℝ, ((u : Pos d →L[ℝ] Pos d) + t • H).det =
      (u : Pos d →L[ℝ] Pos d).det * (1 + t • matOf d M).det := by
    intro t
    rw [hfac t, det_eq_matOf, matOf_mul, Matrix.det_mul, matOf_add, matOf_smul, matOf_one,
      ← det_eq_matOf]
  have htr : Matrix.trace (matOf d M) = ∑ e : Fin d, ∑ c : Fin d,
      inner ℝ (eV e) ((↑u⁻¹ : Pos d →L[ℝ] Pos d) (eV c)) * inner ℝ (eV c) (H (eV e)) := by
    rw [hM, matOf_mul, Matrix.trace]
    simp [Matrix.mul_apply, matOf_apply]
  have hpoly : HasDerivAt (fun t : ℝ => (1 + t • matOf d M).det) (Matrix.trace (matOf d M)) 0 := by
    set q := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • (matOf d M).map Polynomial.C)).divX.divX with hq
    have hform : (fun t : ℝ => (1 + t • matOf d M).det) =
        fun t => 1 + Matrix.trace (matOf d M) * t + q.eval t * t ^ 2 := by
      funext t
      exact Matrix.det_one_add_smul t (matOf d M)
    rw [hform]
    have h1 : HasDerivAt (fun t : ℝ => 1 + Matrix.trace (matOf d M) * t) (Matrix.trace (matOf d M)) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul (Matrix.trace (matOf d M))).const_add 1).congr_deriv
        (mul_one _)
    have h2 : HasDerivAt (fun t : ℝ => q.eval t * t ^ 2) 0 0 :=
      ((q.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by simp)
    exact (h1.add h2).congr_deriv (by simp)
  have := (hpoly.const_mul (u : Pos d →L[ℝ] Pos d).det)
  rw [htr] at this
  have hfun : (fun t : ℝ => ((u : Pos d →L[ℝ] Pos d) + t • H).det) =
      fun t => (u : Pos d →L[ℝ] Pos d).det * (1 + t • matOf d M).det := funext hdet
  rw [hfun]
  exact this

/-- Jacobi's formula for the Fréchet derivative of `det` at an invertible `A`, in coordinates. -/
theorem fderiv_det_apply (A H : Pos d →L[ℝ] Pos d) (hA : IsUnit A) :
    fderiv ℝ (fun f : Pos d →L[ℝ] Pos d => f.det) A H =
      A.det * ∑ e : Fin d, ∑ c : Fin d, inner ℝ (eV e) (Ring.inverse A (eV c)) * inner ℝ (eV c) (H (eV e)) := by
  have hdet : DifferentiableAt ℝ (fun f : Pos d →L[ℝ] Pos d => f.det) A :=
    ((contDiff_det_euclid d).differentiable (by simp)) A
  have hline : HasDerivAt (fun t : ℝ => A + t • H) H 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add A
  have hA00 : (fun t : ℝ => A + t • H) 0 = A := by
    ext x
    simp
  have hA0 : HasFDerivAt (fun f : Pos d →L[ℝ] Pos d => f.det)
      (fderiv ℝ (fun f : Pos d →L[ℝ] Pos d => f.det) A) ((fun t : ℝ => A + t • H) 0) := by
    rw [hA00]
    exact hdet.hasFDerivAt
  have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hA0 hline
  exact h1.unique (hasDerivAt_det_add_smul A H hA)

end KineticRiesz.Impl.LaneO.Packet
end
