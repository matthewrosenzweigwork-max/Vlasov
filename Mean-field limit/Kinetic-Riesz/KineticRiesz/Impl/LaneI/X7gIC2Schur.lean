module

public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

/-!
# X7g IC.2 Schur step: `det A = A 0 0 * det (D - C B / A 0 0)` for `(1+d)`-square matrices

Used for the moment matrix `A_h` of IC.2 (source l.8936-8939, `det A_h = m^{d+1} det Sigma`).
Index `0` is the first (mass) coordinate; `k.succ` are the velocity coordinates.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC2

/-- Split `Fin (d+1)` as `Fin 1 ⊕ Fin d`: coordinate 0 first, then the velocity coordinates. -/
def splitEquiv (d : ℕ) : Fin (d + 1) ≃ Fin 1 ⊕ Fin d :=
  (finCongr (by omega : d + 1 = 1 + d)).trans finSumFinEquiv.symm

theorem splitEquiv_zero (d : ℕ) : splitEquiv d 0 = Sum.inl 0 := by
  rw [splitEquiv, Equiv.trans_apply, Equiv.symm_apply_eq]
  ext
  simp [finSumFinEquiv]

theorem splitEquiv_succ (d : ℕ) (k : Fin d) : splitEquiv d k.succ = Sum.inr k := by
  rw [splitEquiv, Equiv.trans_apply, Equiv.symm_apply_eq]
  ext
  simp [finSumFinEquiv]
  omega

theorem symm_inl_zero (d : ℕ) (i : Fin 1) : (splitEquiv d).symm (Sum.inl i) = 0 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [Equiv.symm_apply_eq, splitEquiv_zero]

theorem symm_inr (d : ℕ) (k : Fin d) : (splitEquiv d).symm (Sum.inr k) = k.succ := by
  rw [Equiv.symm_apply_eq, splitEquiv_succ]

/-- Schur complement expansion of a `(1+d)`-square real matrix at a nonzero corner entry. -/
theorem det_eq_schur {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hm : A 0 0 ≠ 0) :
    A.det = A 0 0 *
      (Matrix.of fun k l : Fin d => A k.succ l.succ - A k.succ 0 * A 0 l.succ / A 0 0).det := by
  classical
  letI : Invertible (A 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    ⟨(A 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ), by simp [smul_smul, hm], by simp [smul_smul, hm]⟩
  have hB : Matrix.reindex (splitEquiv d) (splitEquiv d) A =
      Matrix.fromBlocks (A 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (Matrix.of fun (_ : Fin 1) (k : Fin d) => A 0 k.succ)
        (Matrix.of fun (k : Fin d) (_ : Fin 1) => A k.succ 0)
        (Matrix.of fun k l : Fin d => A k.succ l.succ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi; subst hj
      simp [Matrix.reindex_apply, symm_inl_zero]
    · simp [Matrix.reindex_apply, symm_inl_zero, symm_inr]
    · simp [Matrix.reindex_apply, symm_inl_zero, symm_inr]
    · simp [Matrix.reindex_apply, symm_inr]
  rw [← Matrix.det_reindex_self (splitEquiv d) A, hB, Matrix.det_fromBlocks₁₁]
  have hinv : ⅟(A 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (A 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
  rw [hinv]
  congr 1
  · simp
  · congr 1
    ext k l
    simp [Matrix.mul_apply, Matrix.smul_mul, Matrix.mul_smul, Fin.sum_univ_one, div_eq_inv_mul, sub_eq_add_neg]
    ring

end KineticRiesz.Impl.LaneI.X7gIC2
