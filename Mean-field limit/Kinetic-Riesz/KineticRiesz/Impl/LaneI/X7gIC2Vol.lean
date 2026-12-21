module

public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false

/-!
# X7g IC.2 step (d), geometry: volume of the ellipsoid `{v | |L (v - p)| <= R}` (source l.8944-8950)

For a real matrix `L` with `det L != 0`, `vol {v | sum_i (sum_k L_ik (v_k - p_k))^2 <= R^2} = |det L|^(-1) R^d vol(B_1)`
in `Pos d` with Lebesgue measure (`Measure.addHaar_preimage_linearMap` and `Measure.addHaar_closedBall`).
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC2

open MeasureTheory Metric

/-- The ellipsoid `{v | |L (v - p)|^2 <= R^2}` in `Pos d`. -/
def ellipsoid {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ) (R : ℝ) : Set (Pos d) :=
  {v | ∑ i, (∑ k, L i k * (v k - p k)) ^ 2 ≤ R ^ 2}

theorem measurableSet_ellipsoid {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ) (R : ℝ) :
    MeasurableSet (ellipsoid L p R) := by
  have hc : Continuous fun v : Pos d => ∑ i, (∑ k, L i k * (v k - p k)) ^ 2 := by
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.pow (continuous_finsetSum _ fun k _ => ?_) 2
    exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).sub continuous_const)
  exact (isClosed_le hc continuous_const).measurableSet

theorem det_toEuclideanLin {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.det (Matrix.toEuclideanLin L) = L.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

theorem toEuclideanLin_apply_coord {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (w : Pos d) (i : Fin d) :
    (Matrix.toEuclideanLin L w) i = ∑ k, L i k * w k := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem ellipsoid_eq_preimage {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ) {R : ℝ}
    (hR : 0 ≤ R) :
    ellipsoid L p R = (fun v : Pos d => v + (-(WithLp.toLp 2 p : Pos d))) ⁻¹'
      ((Matrix.toEuclideanLin L : Pos d →ₗ[ℝ] Pos d) ⁻¹' closedBall (0 : Pos d) R) := by
  ext v
  simp only [ellipsoid, Set.mem_ofPred_eq, Set.mem_preimage, mem_closedBall_zero_iff,
    EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_le_left hR]
  simp only [toEuclideanLin_apply_coord]
  have : ∀ i : Fin d,
      (∑ k, L i k * (v + -(WithLp.toLp 2 p : Pos d)) k) = ∑ k, L i k * (v k - p k) := by
    intro i
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [sub_eq_add_neg]
  simp only [this]

theorem volume_ellipsoid {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.det ≠ 0) (p : Fin d → ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    volume (ellipsoid L p R) =
      ENNReal.ofReal |L.det⁻¹| * (ENNReal.ofReal (R ^ d) * volume (ball (0 : Pos d) 1)) := by
  have hT : LinearMap.det (Matrix.toEuclideanLin L : Pos d →ₗ[ℝ] Pos d) ≠ 0 := by
    rw [det_toEuclideanLin]; exact hL
  rw [ellipsoid_eq_preimage L p hR, measure_preimage_add_right,
    Measure.addHaar_preimage_linearMap volume hT, det_toEuclideanLin,
    Measure.addHaar_closedBall volume _ hR, finrank_euclideanSpace_fin]

theorem volume_ellipsoid_ne_top {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.det ≠ 0)
    (p : Fin d → ℝ) {R : ℝ} (hR : 0 ≤ R) : volume (ellipsoid L p R) ≠ ⊤ := by
  rw [volume_ellipsoid hL p hR]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)).ne

theorem volume_real_ellipsoid {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.det ≠ 0)
    (p : Fin d → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (ellipsoid L p R) = |L.det|⁻¹ * (R ^ d * volume.real (ball (0 : Pos d) 1)) := by
  rw [measureReal_def, volume_ellipsoid hL p hR, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (pow_nonneg hR _), measureReal_def,
    abs_inv]

end KineticRiesz.Impl.LaneI.X7gIC2
