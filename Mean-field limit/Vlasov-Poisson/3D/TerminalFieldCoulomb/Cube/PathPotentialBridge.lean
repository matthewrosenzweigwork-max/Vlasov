import Mathlib
import TerminalFieldCoulomb.Cube.PathPotentialC2
import TerminalFieldCoulomb.Cube.ClipTermC2

/-!
# The `V`-antecedents for `pathPotential`: abstract bridge (A57 item 4; the corresponding source passage, the corresponding source passage)

`cube_smooth_regularity_marked` needs `hVm, hVC, hV0, hV1, hV2` for `σ ∈ [0, T]` and
`pathWeighted_forward_eq` needs joint continuity `hVc` of `V` on all of `ℝ × PS N`.  The potential
`pathPotential … u` only involves `u(σ)` for `σ ∈ [0, t]`; the transition function `u` is controlled
there only (the window of `pres_backward_C3`).  `clampTime t` is the continuous retraction
`ℝ → [0, t]`, equal to the identity on `[0, t]`, and `uClamp t u σ = u (clampTime t σ)` is the
extension of `u|[0,t]` to `ℝ` used only to state the *global* continuity; it agrees with `u` on
`[0, t]`, so all path weights up to time `s ≤ t` are unchanged.

`pathPotential_clamp_hyps`: for `u(σ) ∈ C³(Phase1)` with bounds `a₀, a₁, a₂` on `D, D², D³`,
`(σ, z) ↦ D(u σ)(z)` continuous on `[0, t] × Phase1`, and clip compensators `C²` with bounds
`c₀, c₁, c₂` for `σ ∈ [0, t]`, the clamped path potential is continuous on `ℝ × PS N`, `C²` in `y`
on `[0, t]`, and obeys `hV0, hV1, hV2` with the constants of `pathPotential_C2`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential

/-- The continuous retraction `ℝ → [0, t]`. -/
noncomputable def clampTime (t σ : ℝ) : ℝ := max 0 (min σ t)

theorem continuous_clampTime (t : ℝ) : Continuous (clampTime t) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clampTime_mem {t : ℝ} (ht : 0 ≤ t) (σ : ℝ) : clampTime t σ ∈ Icc 0 t :=
  ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩

theorem clampTime_of_mem {t σ : ℝ} (hσ : σ ∈ Icc 0 t) : clampTime t σ = σ := by
  unfold clampTime
  rw [min_eq_left hσ.2, max_eq_right hσ.1]

/-- The extension of `u|[0,t]` to `ℝ` by `u (clampTime t σ)`. -/
noncomputable def uClamp (t : ℝ) (u : ℝ → Phase1 → ℝ) : ℝ → Phase1 → ℝ :=
  fun σ => u (clampTime t σ)

theorem uClamp_of_mem {t σ : ℝ} (u : ℝ → Phase1 → ℝ) (hσ : σ ∈ Icc 0 t) :
    uClamp t u σ = u σ := by
  unfold uClamp; rw [clampTime_of_mem hσ]

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Abstract discharge of `hVc, hVC, hV0, hV1, hV2` for `pathPotential`** (the corresponding source passage, the corresponding source passage). -/
theorem pathPotential_clamp_hyps {N : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ}
    {E : ℝ → Space → Space} (hξ : IsClipProfile ξ) (hψ : IsRadialMollifier ψ) (ha : 0 < a)
    (hb : Continuous b) (hbpos : ∀ s, 0 < b s) (hE : Continuous (uncurry E))
    {t : ℝ} (ht : 0 ≤ t) {u : ℝ → Phase1 → ℝ} (hU : ∀ σ ∈ Icc 0 t, ContDiff ℝ 3 (u σ))
    (hDuc : ContinuousOn (fun p : ℝ × Phase1 => fderiv ℝ (u p.1) p.2) (Icc 0 t ×ˢ univ))
    {a₀ a₁ a₂ : ℝ} (h₀ : ∀ σ ∈ Icc 0 t, ∀ z, ‖fderiv ℝ (u σ) z‖ ≤ a₀)
    (h₁ : ∀ σ ∈ Icc 0 t, ∀ z, ‖fderiv ℝ (fderiv ℝ (u σ)) z‖ ≤ a₁)
    (h₂ : ∀ σ ∈ Icc 0 t, ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u σ))) z‖ ≤ a₂) {c₀ c₁ c₂ : ℝ}
    (hc : ∀ σ ∈ Icc 0 t, ∀ j : Fin N,
      ContDiff ℝ 2 (fun x : Cfg N => clipTerm ψ ξ a b E N σ x j) ∧
        (∀ x, ‖clipTerm ψ ξ a b E N σ x j‖ ≤ c₀) ∧
        (∀ x, ‖fderiv ℝ (fun x : Cfg N => clipTerm ψ ξ a b E N σ x j) x‖ ≤ c₁) ∧
        ∀ x, ‖fderiv ℝ (fderiv ℝ (fun x : Cfg N => clipTerm ψ ξ a b E N σ x j)) x‖ ≤ c₂) :
    Continuous (uncurry (pathPotential ψ ξ a b E N (uClamp t u))) ∧
      (∀ σ ∈ Icc 0 t, pathPotential ψ ξ a b E N (uClamp t u) σ = pathPotential ψ ξ a b E N u σ) ∧
      (∀ σ ∈ Icc 0 t, ContDiff ℝ 2 (pathPotential ψ ξ a b E N (uClamp t u) σ)) ∧
      (∀ σ ∈ Icc 0 t, ∀ y, |pathPotential ψ ξ a b E N (uClamp t u) σ y| ≤ N * (a₀ * c₀)) ∧
      (∀ σ ∈ Icc 0 t, ∀ y,
        ‖fderiv ℝ (pathPotential ψ ξ a b E N (uClamp t u) σ) y‖ ≤ N * (a₀ * c₁ + a₁ * c₀)) ∧
      ∀ σ ∈ Icc 0 t, ∀ y,
        ‖fderiv ℝ (fderiv ℝ (pathPotential ψ ξ a b E N (uClamp t u) σ)) y‖ ≤
          N * (a₀ * c₂ + 2 * (a₁ * c₁) + a₂ * c₀) := by
  have heq : ∀ σ ∈ Icc 0 t, pathPotential ψ ξ a b E N (uClamp t u) σ =
      pathPotential ψ ξ a b E N u σ := fun σ hσ => by
    funext y
    unfold pathPotential
    rw [uClamp_of_mem u hσ]
  have key := fun σ (hσ : σ ∈ Icc 0 t) => pathPotential_C2 (N := N) (ψ := ψ) (ξ := ξ) (a := a)
    (b := b) (E := E) (u := u) (σ := σ) (hU σ hσ) (h₀ σ hσ) (h₁ σ hσ) (h₂ σ hσ) (hc σ hσ)
  refine ⟨?_, heq, fun σ hσ => ?_, fun σ hσ y => ?_, fun σ hσ y => ?_, fun σ hσ y => ?_⟩
  · unfold pathPotential uncurry
    refine continuous_finsetSum _ fun j _ => ?_
    have hA : Continuous fun q : ℝ × PS N => fderiv ℝ (uClamp t u q.1) (psProjL N j q.2) := by
      have hf : Continuous fun q : ℝ × PS N => (clampTime t q.1, psProjL N j q.2) :=
        ((continuous_clampTime t).comp continuous_fst).prodMk
          ((psProjL N j).continuous.comp continuous_snd)
      exact hDuc.comp_continuous hf fun q => ⟨clampTime_mem ht q.1, mem_univ _⟩
    have hc' : Continuous fun q : ℝ × PS N => ((0 : Space), clipTerm ψ ξ a b E N q.1 q.2.1 j) :=
      continuous_const.prodMk (continuous_clipTerm_pair hξ hψ ha hb hbpos hE j)
    exact hA.clm_apply hc'
  · rw [heq σ hσ]; exact (key σ hσ).1
  · rw [heq σ hσ]; exact (key σ hσ).2.1 y
  · rw [heq σ hσ]; exact (key σ hσ).2.2.1 y
  · rw [heq σ hσ]; exact (key σ hσ).2.2.2 y

end TerminalFieldCoulomb.Cube
