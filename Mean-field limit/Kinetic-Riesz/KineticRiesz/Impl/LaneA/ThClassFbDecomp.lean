module

public import KineticRiesz.Impl.LaneA.ThClassWithinGrid
public import KineticRiesz.Frozen.LaneF.GridWeight

/-!
# th:class TC-18b/c piece 5b (author A): splitting `ẇ_i(α)` (source l.4641-4650, l.4780-4796)

The rotated-back force on particle `(i,α)` minus the eq:reps force on `X_i` equals
`N⁻¹ W_i(α) + ∑_{j ≠ i} ω_j (T_ij(α) + Q_ij(α))`, where
- `W_i(α) = ∑_{β ≠ 0} (K_s(X_i + y_i(α) - O_β(X_i + y_i(α+β))) - K_s(X_i - O_β X_i))` (within the grid),
- `T_ij(α) = M_j⁻¹ ∑_{α'} (K_s(X_i + y_i(α) - O_{α'-α}(X_j + y_j(α'))) - K_s(X_i - O_{α'-α}X_j))` (deformation),
- `Q_ij(α) = M_j⁻¹ ∑_{α'} K_s(X_i - O_{α'-α}X_j) - F_ij` (quadrature, with `F_ij` the eq:reps pair force).
This is pure algebra: rotation equivariance, `O_{-α}O_{α'} = O_{α'-α}`, `ω_j = M_j/N`.
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace KineticRiesz.Impl.LaneA.ThClassFb

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClass
  KineticRiesz.Impl.LaneA.ThClassWithinGrid

variable {d q : ℕ}

theorem rot_smul_vec (hq : 2 * q ≤ d) (a : Fin q → ℝ) (c : ℝ) (x : Pos d) :
    planeRotation q hq a (c • x) = c • planeRotation q hq a x :=
  (rotCLM q hq a).map_smul c x

/-- Splitting the sum over all other particles into the own grid and the other grids. -/
theorem sum_sigma_erase {n : ℕ} {side : Fin n → Fin q → ℕ} {E : Type*} [AddCommGroup E]
    (f : (Σ j, GridIdx (side j)) → E) (i : Fin n) (α : GridIdx (side i)) :
    ∑ b ∈ (Finset.univ : Finset (Σ j, GridIdx (side j))).erase ⟨i, α⟩, f b =
      ∑ α' ∈ (Finset.univ : Finset (GridIdx (side i))).erase α, f ⟨i, α'⟩ +
        ∑ j ∈ Finset.univ.erase i, ∑ α' : GridIdx (side j), f ⟨j, α'⟩ := by
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Σ j, GridIdx (side j))) f (mem_univ ⟨i, α⟩)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (GridIdx (side i))) (fun α' => f ⟨i, α'⟩)
    (mem_univ α)
  have h3 := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
    (fun j => ∑ α' : GridIdx (side j), f ⟨j, α'⟩) (mem_univ i)
  have h4 : ∑ b : (Σ j, GridIdx (side j)), f b = ∑ j, ∑ α' : GridIdx (side j), f ⟨j, α'⟩ :=
    Fintype.sum_sigma f
  rw [h4, ← h3, ← h2] at h1
  rw [add_assoc] at h1
  exact add_left_cancel h1

/-- The rotated-back between-grid summand. -/
theorem rot_back_between (hq : 2 * q ≤ d) (s : ℝ) (a a' : Fin q → ℝ) (Z Z' : Pos d) :
    planeRotation q hq (-a) (rieszForce s (planeRotation q hq a Z - planeRotation q hq a' Z')) =
      rieszForce s (Z - planeRotation q hq (a' - a) Z') := by
  rw [← rieszForce_rot, rot_sub_vec, rot_neg_rot, rot_comp, neg_add_eq_sub]

/-- **The splitting of `ẇ_i(α)`.** `F j` is the eq:reps pair force on `X_i` from grid `j`. -/
theorem wdot_decomp (hq : 2 * q ≤ d) (s : ℝ) {n : ℕ} (side : Fin n → Fin q → ℕ)
    (hS : ∀ i l, 0 < side i l) (N : ℕ) (X : Fin n → Pos d) (y : (i : Fin n) → GridIdx (side i) → Pos d)
    (i : Fin n) (α : GridIdx (side i)) (F : Fin n → Pos d) :
    planeRotation q hq (-gridAngle α)
        ((N : ℝ)⁻¹ • ∑ b ∈ (Finset.univ : Finset (Σ j, GridIdx (side j))).erase ⟨i, α⟩,
          rieszForce s (planeRotation q hq (gridAngle α) (X i + y i α) -
            planeRotation q hq (gridAngle b.2) (X b.1 + y b.1 b.2))) -
      (selfForce s q hq N (side i) (X i) + ∑ j ∈ Finset.univ.erase i, gridWeight N side j • F j) =
    (N : ℝ)⁻¹ • ∑ β ∈ nzIdx (side i),
        (rieszForce s (X i + y i α - planeRotation q hq (gridAngle β) (X i + y i (α + β))) -
          rieszForce s (X i - planeRotation q hq (gridAngle β) (X i))) +
      ∑ j ∈ Finset.univ.erase i, gridWeight N side j •
        ((Fintype.card (GridIdx (side j)) : ℝ)⁻¹ • ∑ α' : GridIdx (side j),
            (rieszForce s (X i + y i α - planeRotation q hq (gridAngle α' - gridAngle α) (X j + y j α')) -
              rieszForce s (X i - planeRotation q hq (gridAngle α' - gridAngle α) (X j))) +
          ((Fintype.card (GridIdx (side j)) : ℝ)⁻¹ • ∑ α' : GridIdx (side j),
              rieszForce s (X i - planeRotation q hq (gridAngle α' - gridAngle α) (X j)) - F j)) := by
  rw [sum_sigma_erase (side := side)
    (fun b => rieszForce s (planeRotation q hq (gridAngle α) (X i + y i α) -
      planeRotation q hq (gridAngle b.2) (X b.1 + y b.1 b.2))) i α]
  rw [rot_smul_vec, rot_add_vec, within_rotate_back hq s (hS i) (fun γ => X i + y i γ) α]
  simp only [rot_sum, rot_back_between]
  have hself : selfForce s q hq N (side i) (X i) =
      (N : ℝ)⁻¹ • ∑ β ∈ nzIdx (side i), rieszForce s (X i - planeRotation q hq (gridAngle β) (X i)) := rfl
  have hw : ∀ j : Fin n, gridWeight N side j • ((Fintype.card (GridIdx (side j)) : ℝ)⁻¹ •
      ∑ α' : GridIdx (side j), rieszForce s (X i + y i α - planeRotation q hq (gridAngle α' - gridAngle α)
        (X j + y j α'))) = (N : ℝ)⁻¹ • ∑ α' : GridIdx (side j),
          rieszForce s (X i + y i α - planeRotation q hq (gridAngle α' - gridAngle α) (X j + y j α')) := by
    intro j
    have hc : (Fintype.card (GridIdx (side j)) : ℝ) ≠ 0 := by
      have : 0 < Fintype.card (GridIdx (side j)) := Fintype.card_pos_iff.2 ⟨fun l => ⟨0, hS j l⟩⟩
      exact_mod_cast this.ne'
    rw [smul_smul]
    congr 1
    rw [gridWeight]
    field_simp
  have hw' : ∀ j : Fin n, gridWeight N side j •
      ((Fintype.card (GridIdx (side j)) : ℝ)⁻¹ • ∑ α' : GridIdx (side j),
          (rieszForce s (X i + y i α - planeRotation q hq (gridAngle α' - gridAngle α) (X j + y j α')) -
            rieszForce s (X i - planeRotation q hq (gridAngle α' - gridAngle α) (X j))) +
        ((Fintype.card (GridIdx (side j)) : ℝ)⁻¹ • ∑ α' : GridIdx (side j),
            rieszForce s (X i - planeRotation q hq (gridAngle α' - gridAngle α) (X j)) - F j)) =
      (N : ℝ)⁻¹ • ∑ α' : GridIdx (side j),
          rieszForce s (X i + y i α - planeRotation q hq (gridAngle α' - gridAngle α) (X j + y j α')) -
        gridWeight N side j • F j := by
    intro j
    rw [Finset.sum_sub_distrib, smul_sub, sub_add_sub_cancel, smul_sub, hw j]
  rw [Finset.sum_congr rfl (fun j _ => hw' j), hself, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    smul_sub, smul_add, Finset.smul_sum (s := Finset.univ.erase i)]
  abel

end KineticRiesz.Impl.LaneA.ThClassFb
