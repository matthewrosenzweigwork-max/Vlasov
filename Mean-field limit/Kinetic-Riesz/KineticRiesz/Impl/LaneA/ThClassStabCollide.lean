module

public import KineticRiesz.Impl.LaneA.ThClassStabArray

/-!
# th:class TC-19 layer 6a (author A): the collision bounds (source l.4859-4865)

`cross_lower`: `|x_{i,α} - x_{j,α'}| ≥ D_ij - |y_i(α)| - |y_j(α')|` (distinct grids).
`exists_within_lower`: `|x_{i,γ} - x_{i,γ+α}| ≥ |X_i - O_α X_i| - |D_+ y_i|_{ρ,0} ≥ (2δ/π) r - C r |y_i|_{ρ,1}`, with
`r = |α̃|` the shortest-representative angle, by the radius bound and eq:diff (TC-18a, `tc18a_diff`).
-/

set_option autoImplicit false

@[expose] public section

open Set

namespace KineticRiesz.Impl.LaneA.ThClassStab

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClassWithinGrid
  KineticRiesz.Impl.LaneA.ThClassSubmult KineticRiesz.Impl.LaneA.ThClassDiff

variable {d q : ℕ}

theorem cross_lower (hq : 2 * q ≤ d) (a a' : Fin q → ℝ) (X X' y y' : Pos d) :
    gridDist q hq X X' - ‖y‖ - ‖y'‖ ≤
      ‖planeRotation q hq a (X + y) - planeRotation q hq a' (X' + y')‖ := by
  have hiso : ‖planeRotation q hq a X - planeRotation q hq a' X'‖ = ‖X - planeRotation q hq (-a + a') X'‖ := by
    rw [← norm_planeRotation q hq (-a), rot_sub_vec, rot_neg_rot, rot_comp]
  have hg := gridDist_le_dist_rot q hq X X' (-a + a')
  have heq : planeRotation q hq a (X + y) - planeRotation q hq a' (X' + y') =
      (planeRotation q hq a X - planeRotation q hq a' X') +
        (planeRotation q hq a y - planeRotation q hq a' y') := by
    rw [rot_add_vec, rot_add_vec]; abel
  rw [heq]
  have h1 := norm_sub_norm_le (planeRotation q hq a X - planeRotation q hq a' X')
    (-(planeRotation q hq a y - planeRotation q hq a' y'))
  rw [sub_neg_eq_add, norm_neg] at h1
  have h2 := norm_sub_le (planeRotation q hq a y) (planeRotation q hq a' y')
  rw [norm_planeRotation, norm_planeRotation] at h2
  linarith

theorem exists_within_lower (hq : 2 * q ≤ d) (hq0 : 0 < q) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ (S : Fin q → ℕ), (∀ l, 0 < S l) → ∀ (α γ : GridIdx S) (ρ : ℝ), 0 ≤ ρ →
      ∀ (y : GridIdx S → Pos d) (X : Pos d) (δ : ℝ), 0 < δ → (∀ l, δ ≤ planeRadius q hq l X) →
        2 * δ / Real.pi * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)‖ -
            Cd * ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)‖ * anorm ρ 1 y ≤
          ‖planeRotation q hq (gridAngle γ) (X + y γ) -
            planeRotation q hq (gridAngle (γ + α)) (X + y (γ + α))‖ := by
  obtain ⟨C, hC, h⟩ := tc18a_diff d q hq hq0
  refine ⟨C, hC, fun S hS α γ ρ hρ y X δ hδ hX => ?_⟩
  have h1 := h S hS α ρ hρ y
  dsimp only at h1
  set r := ‖fun l => 2 * Real.pi * (shortRep (α l) : ℝ) / (S l : ℝ)‖
  set Dp : GridIdx S → Pos d := fun γ => y γ - planeRotation q hq (gridAngle α) (y (γ + α)) with hDp
  have hDpb : ‖Dp γ‖ ≤ C * r * anorm ρ 1 y :=
    (norm_le_anorm hS hρ Dp γ).trans h1.1
  have hgeo := (r_le_norm_sub_rot hq α hδ X hX).1
  have heq : planeRotation q hq (gridAngle γ) (X + y γ) -
      planeRotation q hq (gridAngle (γ + α)) (X + y (γ + α)) =
      planeRotation q hq (gridAngle γ) ((X - planeRotation q hq (gridAngle α) X) + Dp γ) := by
    rw [rot_gridAngle_add, ← rot_comp]
    simp only [hDp, rot_add_vec, rot_sub_vec]
    abel
  rw [heq, norm_planeRotation]
  have h2 := norm_sub_norm_le (X - planeRotation q hq (gridAngle α) X) (-Dp γ)
  rw [sub_neg_eq_add, norm_neg] at h2
  linarith

end KineticRiesz.Impl.LaneA.ThClassStab
