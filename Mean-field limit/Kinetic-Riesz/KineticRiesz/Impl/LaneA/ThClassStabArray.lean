module

public import KineticRiesz.Impl.LaneA.ThClassWithinGrid
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.phaseRotation
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# th:class TC-19 layer 4 (author A): the deformation arrays of a solution (source l.4823-4830)

For a solution `Zc` of eq:ode on the array and representatives `Ξ` solving eq:reps, the source writes
`x_{i,α} = O_α(X_i + y_i(α))`, `v_{i,α} = O_α(V_i + w_i(α))` with `ẏ_i = w_i`. Here `yA`, `wA` are these arrays,
`x_eq` recovers `x_{i,α}`, and `hasDerivWithinAt_yA`/`_wA` give `ẏ = w` and
`ẇ_i(α) = O_{-α}(force on (i,α)) - (eq:reps acceleration of Ξ_i)`.
-/

set_option autoImplicit false

@[expose] public section

open Set

namespace KineticRiesz.Impl.LaneA.ThClassStab

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneA.ThClassWithinGrid

variable {d q : ℕ}

/-- Position deformation `y_i(α) = O_{-α} x_{i,α} - X_i`. -/
noncomputable def yA (hq : 2 * q ≤ d) {ng : ℕ} {sd : Fin ng → Fin q → ℕ}
    (Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d) (Ξ : ℝ → Fin ng → Phase d) (t : ℝ)
    (i : Fin ng) (α : GridIdx (sd i)) : Pos d :=
  planeRotation q hq (-gridAngle α) (Zc t ⟨i, α⟩).1 - (Ξ t i).1

/-- Velocity deformation `w_i(α) = O_{-α} v_{i,α} - V_i`. -/
noncomputable def wA (hq : 2 * q ≤ d) {ng : ℕ} {sd : Fin ng → Fin q → ℕ}
    (Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d) (Ξ : ℝ → Fin ng → Phase d) (t : ℝ)
    (i : Fin ng) (α : GridIdx (sd i)) : Pos d :=
  planeRotation q hq (-gridAngle α) (Zc t ⟨i, α⟩).2 - (Ξ t i).2

theorem rot_rot_neg (hq : 2 * q ≤ d) (a : Fin q → ℝ) (x : Pos d) :
    planeRotation q hq a (planeRotation q hq (-a) x) = x := by
  rw [rot_comp, add_neg_cancel, rot_zero]

theorem x_eq (hq : 2 * q ≤ d) {ng : ℕ} {sd : Fin ng → Fin q → ℕ}
    (Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d) (Ξ : ℝ → Fin ng → Phase d) (t : ℝ)
    (i : Fin ng) (α : GridIdx (sd i)) :
    planeRotation q hq (gridAngle α) ((Ξ t i).1 + yA hq Zc Ξ t i α) = (Zc t ⟨i, α⟩).1 := by
  rw [yA, add_sub_cancel, rot_rot_neg]

theorem v_eq (hq : 2 * q ≤ d) {ng : ℕ} {sd : Fin ng → Fin q → ℕ}
    (Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d) (Ξ : ℝ → Fin ng → Phase d) (t : ℝ)
    (i : Fin ng) (α : GridIdx (sd i)) :
    planeRotation q hq (gridAngle α) ((Ξ t i).2 + wA hq Zc Ξ t i α) = (Zc t ⟨i, α⟩).2 := by
  rw [wA, add_sub_cancel, rot_rot_neg]

/-- The array in phase space: `Z_{i,α} - O_α Ξ_i = O_α (y_i(α), w_i(α))`. -/
theorem phase_sub_eq (hq : 2 * q ≤ d) {ng : ℕ} {sd : Fin ng → Fin q → ℕ}
    (Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d) (Ξ : ℝ → Fin ng → Phase d) (t : ℝ)
    (i : Fin ng) (α : GridIdx (sd i)) :
    Zc t ⟨i, α⟩ - phaseRotation q hq (gridAngle α) (Ξ t i) =
      (planeRotation q hq (gridAngle α) (yA hq Zc Ξ t i α),
        planeRotation q hq (gridAngle α) (wA hq Zc Ξ t i α)) := by
  have h1 := x_eq hq Zc Ξ t i α
  have h2 := v_eq hq Zc Ξ t i α
  rw [rot_add_vec] at h1 h2
  refine Prod.ext ?_ ?_
  · simp only [phaseRotation, Prod.fst_sub]; rw [← h1]; abel
  · simp only [phaseRotation, Prod.snd_sub]; rw [← h2]; abel

theorem hasDerivWithinAt_yA (hq : 2 * q ≤ d) {ng : ℕ} {sd : Fin ng → Fin q → ℕ}
    {Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d} {Ξ : ℝ → Fin ng → Phase d} {s : Set ℝ} {t : ℝ}
    {G : (Σ i, GridIdx (sd i)) → Pos d} {Acc : Fin ng → Pos d}
    (hZ : HasDerivWithinAt Zc (fun b => ((Zc t b).2, G b)) s t)
    (hΞ : ∀ i, HasDerivWithinAt (fun τ => Ξ τ i) ((Ξ t i).2, Acc i) s t)
    (i : Fin ng) (α : GridIdx (sd i)) :
    HasDerivWithinAt (fun τ => yA hq Zc Ξ τ i α) (wA hq Zc Ξ t i α) s t := by
  have h1 := hasDerivWithinAt_pi.1 hZ ⟨i, α⟩
  have h2 := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t h1
  have h3 := (rotCLM q hq (-gridAngle α)).hasFDerivAt.comp_hasDerivWithinAt t h2
  have h4 := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t (hΞ i)
  exact h3.sub h4

theorem hasDerivWithinAt_wA (hq : 2 * q ≤ d) {ng : ℕ} {sd : Fin ng → Fin q → ℕ}
    {Zc : ℝ → (Σ i, GridIdx (sd i)) → Phase d} {Ξ : ℝ → Fin ng → Phase d} {s : Set ℝ} {t : ℝ}
    {G : (Σ i, GridIdx (sd i)) → Pos d} {Acc : Fin ng → Pos d}
    (hZ : HasDerivWithinAt Zc (fun b => ((Zc t b).2, G b)) s t)
    (hΞ : ∀ i, HasDerivWithinAt (fun τ => Ξ τ i) ((Ξ t i).2, Acc i) s t)
    (i : Fin ng) (α : GridIdx (sd i)) :
    HasDerivWithinAt (fun τ => wA hq Zc Ξ τ i α)
      (planeRotation q hq (-gridAngle α) (G ⟨i, α⟩) - Acc i) s t := by
  have h1 := hasDerivWithinAt_pi.1 hZ ⟨i, α⟩
  have h2 := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t h1
  have h3 := (rotCLM q hq (-gridAngle α)).hasFDerivAt.comp_hasDerivWithinAt t h2
  have h4 := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt t (hΞ i)
  exact h3.sub h4

end KineticRiesz.Impl.LaneA.ThClassStab
