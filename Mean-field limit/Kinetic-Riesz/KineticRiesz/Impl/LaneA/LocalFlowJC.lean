module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# A, L1 (lem:local): jointly continuous state derivatives of time-dependent `C^∞` maps

`IsJC G`: every `G t` is `C^∞`, and every state derivative `(t, y) ↦ D^j (G t) y` is jointly continuous.
Closure under the operations that build the lifted (variational) field of L1a:
- a fixed continuous linear map on the left;
- sums;
- a fixed continuous linear map on the right;
- time-independent `C^∞` maps;
- `fderiv`;
- bilinear combination.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA.LocalFlow

open Set
open scoped ContDiff

/-- Every `G t` is `C^∞` and every state derivative is jointly continuous in `(t, y)`. -/
@[expose] def IsJC {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (G : ℝ → E → X) : Prop :=
  (∀ t, ContDiff ℝ ∞ (G t)) ∧
    ∀ j : ℕ, Continuous (fun p : ℝ × E => iteratedFDeriv ℝ j (G p.1) p.2)

variable {E E' X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

theorem IsJC.continuous {G : ℝ → E → X} (hG : IsJC G) :
    Continuous (fun p : ℝ × E => G p.1 p.2) := by
  have h := hG.2 0
  have e : (fun p : ℝ × E => G p.1 p.2) =
      fun p => (continuousMultilinearCurryFin0 ℝ E X) (iteratedFDeriv ℝ 0 (G p.1) p.2) := by
    funext p; simp
  rw [e]; exact (continuousMultilinearCurryFin0 ℝ E X).continuous.comp h

theorem isJC_clm_comp (L : X →L[ℝ] Y) {G : ℝ → E → X} (hG : IsJC G) :
    IsJC (fun t y => L (G t y)) := by
  refine ⟨fun t => L.contDiff.comp (hG.1 t), fun j => ?_⟩
  have e : (fun p : ℝ × E => iteratedFDeriv ℝ j (fun y => L (G p.1 y)) p.2) =
      fun p => ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => E) X Y L
        (iteratedFDeriv ℝ j (G p.1) p.2) := by
    funext p
    rw [ContinuousLinearMap.compContinuousMultilinearMapL_apply]
    exact L.iteratedFDeriv_comp_left (hG.1 p.1).contDiffAt (by exact_mod_cast le_top)
  rw [e]; exact (ContinuousLinearMap.continuous _).comp (hG.2 j)

theorem isJC_add {G G' : ℝ → E → X} (hG : IsJC G) (hG' : IsJC G') :
    IsJC (fun t y => G t y + G' t y) := by
  refine ⟨fun t => (hG.1 t).add (hG'.1 t), fun j => ?_⟩
  have e : (fun p : ℝ × E => iteratedFDeriv ℝ j (fun y => G p.1 y + G' p.1 y) p.2) =
      fun p => iteratedFDeriv ℝ j (G p.1) p.2 + iteratedFDeriv ℝ j (G' p.1) p.2 := by
    funext p
    exact iteratedFDeriv_add_apply ((hG.1 p.1).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hG'.1 p.1).contDiffAt.of_le (by exact_mod_cast le_top))
  rw [e]; exact (hG.2 j).add (hG'.2 j)

theorem isJC_comp_clm (π : E' →L[ℝ] E) {G : ℝ → E → X} (hG : IsJC G) :
    IsJC (fun t p => G t (π p)) := by
  refine ⟨fun t => (hG.1 t).comp π.contDiff, fun j => ?_⟩
  have e : (fun p : ℝ × E' => iteratedFDeriv ℝ j (fun y => G p.1 (π y)) p.2) =
      fun p => ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => π)
        (iteratedFDeriv ℝ j (G p.1) (π p.2)) := by
    funext p
    rw [ContinuousMultilinearMap.compContinuousLinearMapL_apply]
    exact π.iteratedFDeriv_comp_right (hG.1 p.1) p.2 (by exact_mod_cast le_top)
  rw [e]
  exact (ContinuousLinearMap.continuous _).comp
    ((hG.2 j).comp (continuous_fst.prodMk (π.continuous.comp continuous_snd)))

theorem isJC_const {c : E → X} (hc : ContDiff ℝ ∞ c) : IsJC (fun _ : ℝ => c) :=
  ⟨fun _ => hc, fun j =>
    (hc.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp continuous_snd⟩

theorem isJC_fderiv {G : ℝ → E → X} (hG : IsJC G) : IsJC (fun t => fderiv ℝ (G t)) := by
  refine ⟨fun t => (hG.1 t).fderiv_right (by exact_mod_cast le_top), fun j => ?_⟩
  have e : (fun p : ℝ × E => iteratedFDeriv ℝ j (fderiv ℝ (G p.1)) p.2) =
      fun p => continuousMultilinearCurryRightEquiv' ℝ j E X
        (iteratedFDeriv ℝ (j + 1) (G p.1) p.2) := by
    funext p
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [e]; exact (LinearIsometryEquiv.continuous _).comp (hG.2 (j + 1))

/-- Bilinear combinations of `IsJC` maps, at a fixed order `j` (induction on `j`). -/
theorem continuous_iteratedFDeriv_bilinear (j : ℕ) :
    ∀ {X₁ X₂ Z : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂]
      [NormedSpace ℝ X₂] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (Bl : X₁ →L[ℝ] X₂ →L[ℝ] Z) {G₁ : ℝ → E → X₁} {G₂ : ℝ → E → X₂},
      IsJC G₁ → IsJC G₂ →
        Continuous (fun p : ℝ × E => iteratedFDeriv ℝ j (fun y => Bl (G₁ p.1 y) (G₂ p.1 y)) p.2) := by
  induction j with
  | zero =>
    intro X₁ X₂ Z _ _ _ _ _ _ Bl G₁ G₂ h₁ h₂
    have e : (fun p : ℝ × E => iteratedFDeriv ℝ 0 (fun y => Bl (G₁ p.1 y) (G₂ p.1 y)) p.2) =
        fun p => (continuousMultilinearCurryFin0 ℝ E Z).symm (Bl (G₁ p.1 p.2) (G₂ p.1 p.2)) := by
      funext p; rfl
    rw [e]
    exact (LinearIsometryEquiv.continuous _).comp
      (Bl.isBoundedBilinearMap.continuous.comp (h₁.continuous.prodMk h₂.continuous))
  | succ j ih =>
    intro X₁ X₂ Z _ _ _ _ _ _ Bl G₁ G₂ h₁ h₂
    have hd₁ : ∀ t, Differentiable ℝ (G₁ t) := fun t => (h₁.1 t).differentiable (by simp)
    have hd₂ : ∀ t, Differentiable ℝ (G₂ t) := fun t => (h₂.1 t).differentiable (by simp)
    have hfd : ∀ t, fderiv ℝ (fun y => Bl (G₁ t y) (G₂ t y)) =
        fun y => Bl.precompR E (G₁ t y) (fderiv ℝ (G₂ t) y) +
          Bl.precompL E (fderiv ℝ (G₁ t) y) (G₂ t y) := fun t => by
      funext y; exact Bl.fderiv_of_bilinear (hd₁ t y) (hd₂ t y)
    have hR := ih (Bl.precompR E) h₁ (isJC_fderiv h₂)
    have hL := ih (Bl.precompL E) (isJC_fderiv h₁) h₂
    have hsm : ∀ t, ContDiff ℝ ∞ (fun y => Bl.precompR E (G₁ t y) (fderiv ℝ (G₂ t) y)) ∧
        ContDiff ℝ ∞ (fun y => Bl.precompL E (fderiv ℝ (G₁ t) y) (G₂ t y)) := fun t =>
      ⟨(Bl.precompR E).isBoundedBilinearMap.contDiff.comp
          ((h₁.1 t).prodMk ((isJC_fderiv h₂).1 t)),
        (Bl.precompL E).isBoundedBilinearMap.contDiff.comp
          (((isJC_fderiv h₁).1 t).prodMk (h₂.1 t))⟩
    have e : (fun p : ℝ × E =>
        iteratedFDeriv ℝ (j + 1) (fun y => Bl (G₁ p.1 y) (G₂ p.1 y)) p.2) =
        fun p => (continuousMultilinearCurryRightEquiv' ℝ j E Z).symm
          (iteratedFDeriv ℝ j (fun y => Bl.precompR E (G₁ p.1 y) (fderiv ℝ (G₂ p.1) y)) p.2 +
            iteratedFDeriv ℝ j (fun y => Bl.precompL E (fderiv ℝ (G₁ p.1) y) (G₂ p.1 y)) p.2) := by
      funext p
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      congr 1
      have h := hfd p.1
      rw [show (fun y => fderiv ℝ (fun y => Bl (G₁ p.1 y) (G₂ p.1 y)) y) =
        fderiv ℝ (fun y => Bl (G₁ p.1 y) (G₂ p.1 y)) from rfl, h]
      exact iteratedFDeriv_add_apply ((hsm p.1).1.contDiffAt.of_le (by exact_mod_cast le_top))
        ((hsm p.1).2.contDiffAt.of_le (by exact_mod_cast le_top))
    rw [e]
    exact (LinearIsometryEquiv.continuous _).comp (hR.add hL)

theorem isJC_bilinear {X₁ X₂ Z : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Bl : X₁ →L[ℝ] X₂ →L[ℝ] Z) {G₁ : ℝ → E → X₁} {G₂ : ℝ → E → X₂} (h₁ : IsJC G₁)
    (h₂ : IsJC G₂) : IsJC (fun t y => Bl (G₁ t y) (G₂ t y)) :=
  ⟨fun t => Bl.isBoundedBilinearMap.contDiff.comp ((h₁.1 t).prodMk (h₂.1 t)),
    fun j => continuous_iteratedFDeriv_bilinear j Bl h₁ h₂⟩

end KineticRiesz.LaneA.LocalFlow
