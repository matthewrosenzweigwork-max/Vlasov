module

public import KineticRiesz.Impl.LaneI.X7gIC2PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

/-!
# X7g IC.2 step (d), algebra: whitening of the centred second-moment matrix (source l.8944-8950)

For a positive definite real matrix `Q` there is `L` with `L Q L^T = 1` and `(det L)^2 det Q = 1`
(`L = (B^{-1})^T` for a factorisation `Q = B^T B`). With `Q = centCov h` and `L` as above,
`int |L (v - mu)|^2 h dv = tr (L Q L^T) = d`, the second-moment identity behind the Markov step.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC2

open MeasureTheory Matrix

/-- Whitening matrix of a positive definite real matrix. -/
theorem exists_whiten {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    ∃ L : Matrix (Fin d) (Fin d) ℝ, L * Q * Lᵀ = 1 ∧ L.det ^ 2 * Q.det = 1 := by
  classical
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.posSemidef.nonneg
  have hBt : star B = Bᵀ := by simp [Matrix.star_eq_conjTranspose]
  rw [hBt] at hB
  have hdetQ : 0 < Q.det := hQ.det_pos
  have hdetB : B.det ^ 2 = Q.det := by
    rw [hB, Matrix.det_mul, Matrix.det_transpose, sq]
  have hBne : B.det ≠ 0 := by
    intro h0
    rw [h0] at hdetB
    nlinarith
  have hU : IsUnit B.det := isUnit_iff_ne_zero.mpr hBne
  refine ⟨(B⁻¹)ᵀ, ?_, ?_⟩
  · have h1 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hU
    have h2 : (B⁻¹)ᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    rw [hB, Matrix.transpose_transpose, ← Matrix.mul_assoc, h2, Matrix.one_mul, h1]
  · rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← hdetB]
    field_simp

theorem mul_mul_transpose_apply_self {d : ℕ} (L Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    (L * Q * Lᵀ) i i = star (L i) ⬝ᵥ (Q *ᵥ L i) := by
  simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, star_trivial, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- Second-moment identity: `int |L (v - mu)|^2 h = tr (L Q L^T) = d` when `L Q L^T = 1`. -/
theorem integral_whitened_sq {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v)
    (hint : Integrable h volume) (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume)
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L * centCov h * Lᵀ = 1) :
    ∫ v : Pos d, (∑ i, (∑ k, L i k * (v k - cmean h k)) ^ 2) * h v ∂volume = (d : ℝ) := by
  have e : ∀ v : Pos d, (∑ i, (∑ k, L i k * (v k - cmean h k)) ^ 2) * h v =
      ∑ i, (∑ k, L i k * (v k - cmean h k)) ^ 2 * h v := fun v => Finset.sum_mul _ _ _
  simp only [e]
  rw [integral_finsetSum _ (fun i _ => integrable_quad_centCov h0 hint hint2 (L i))]
  have : ∀ i : Fin d, ∫ v : Pos d, (∑ k, L i k * (v k - cmean h k)) ^ 2 * h v ∂volume = 1 := by
    intro i
    rw [← quad_centCov h0 hint hint2 (L i), ← mul_mul_transpose_apply_self, hL]
    simp
  simp [this]

end KineticRiesz.Impl.LaneI.X7gIC2
