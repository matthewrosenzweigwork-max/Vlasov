module

public import KineticRiesz.Impl.LaneA.LocalFlowFlow

/-! # Lane H checked helper: rem:stability node RS5, fork step F5a (flow bounds uniform in the field)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (rem:stability; PRD-H-R14b).
Source: rem:stability l.9859-9868; route PRD-H-R14b.
Provenance: the proof of lane A's `LocalFlow.flow_smooth_of` (LaneA.LocalFlowFlow), with lane A's `gflow_bounds` taken BEFORE the
field is chosen. A's statement hides that its constants depend only on `(T, Cs)`; the window length of the RS5 window induction must
be uniform over the members `F j`, so the uniform form is needed.
* `flow_smooth_unif`: for fixed `T` and derivative bounds `Cs`, one sequence `C` bounds the derivatives of orders `≥ 1` of the flow and
  of its inverse on `[-T, T]`, for EVERY jointly continuous field with derivative bounds `Cs`.
Pure analysis on arbitrary fields; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.RemStab

open Set Function
open KineticRiesz.LaneA.LocalFlow

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- F5a. Flow and inverse flow with derivative bounds that depend only on `T` and `Cs`. -/
theorem flow_smooth_unif (T : ℝ) (Cs : ℕ → ℝ) :
    ∃ C : ℕ → ℝ, ∀ {H : ℝ → B → B}, IsJC H → HasDerivBounds Cs H →
    ∃ Y Yi : ℝ → B → B,
      (∀ t z, Y t z = z + ∫ u in (0 : ℝ)..t, H u (Y u z)) ∧
      (∀ t, LeftInverse (Yi t) (Y t) ∧ RightInverse (Yi t) (Y t)) ∧
      (∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t) ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Yi t)) ∧
      (∀ j : ℕ, Continuous (fun p : ℝ × B => iteratedFDeriv ℝ j (Y p.1) p.2)) ∧
      Continuous (fun p : ℝ × B => Yi p.1 p.2) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ t ∈ Icc (-T) T, ∀ z,
        ‖iteratedFDeriv ℝ j (Y t) z‖ ≤ C j ∧ ‖iteratedFDeriv ℝ j (Yi t) z‖ ≤ C j := by
  obtain ⟨C, hC⟩ := gflow_bounds (B := B) (max T 0) (le_max_right _ _) Cs
  refine ⟨C, fun {H} hH hb => ?_⟩
  obtain ⟨Y, hY⟩ := exists_gflow hH hb
  have hK := fun c : ℝ => exists_gflow (isJC_reflF hH c) (hasDerivBounds_reflF hb c)
  choose K hK using hK
  have hYJ := gflow_isJC hH hb hY
  have hKJ := fun c => gflow_isJC (isJC_reflF hH c) (hasDerivBounds_reflF hb c) (hK c)
  refine ⟨Y, fun t => K t t, hY.2,
    fun t => ⟨gflow_left_inv hH hb hY t (hK t), gflow_right_inv hH hb hY t (hK t)⟩,
    fun t => ⟨hYJ.1 t, (hKJ t).1 t⟩, hYJ.2, inv_continuous hH hb hY hK, fun j hj t ht z => ?_⟩
  have ht' : t ∈ Icc (-max T 0) (max T 0) :=
    ⟨by linarith [ht.1, le_max_left T 0], ht.2.trans (le_max_left _ _)⟩
  exact ⟨hC H Y hH hb hY j hj t ht' z,
    hC _ _ (isJC_reflF hH t) (hasDerivBounds_reflF hb t) (hK t) j hj t ht' z⟩

end KineticRiesz.Impl.LaneH.RemStab
