import Mathlib
import TerminalFieldCoulomb.Prescribed.MollifyC3
import TerminalFieldCoulomb.Cube.ClipTermC2

/-!
# Bridge: mollified fields feed `clipTerm_C2` (A57 items 1 and 3; the corresponding source passage, the corresponding source passage)

For `E_ρ = spaceMollify ρ E` with `ρ ∈ C²` compactly supported probability density and a `C¹`
field `E` with `‖E‖ ≤ M`, `‖DE‖ ≤ B`, every time slice satisfies the fderiv-form hypotheses of
`clipTerm_C2`: `ContDiff ℝ 2`, `‖fderiv E_ρ‖ ≤ B`, `‖fderiv (fderiv E_ρ)‖ ≤ B ∫ ‖Dρ‖`
(`spaceMollify_fderiv_hyps`), and `clipTerm_C2` specialises to `E_ρ` (`clipTerm_C2_spaceMollify`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function MeasureTheory
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Potential
  TerminalFieldCoulomb.Existence

variable {ρ : Space → ℝ} {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}

/-- The hypotheses of `clipTerm_C2` hold for every time slice of `spaceMollify ρ E`. -/
theorem spaceMollify_fderiv_hyps (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1) (hE : IsC1SpaceField E DE) {M B : ℝ}
    (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (r : ℝ) :
    ContDiff ℝ 2 (spaceMollify ρ E r) ∧
      (∀ x, ‖fderiv ℝ (spaceMollify ρ E r) x‖ ≤ B) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ (spaceMollify ρ E r)) x‖ ≤ B * ∫ t, ‖fderiv ℝ ρ t‖ := by
  obtain ⟨h1, -, h3, h4, h5, -, -, -, h9, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  have e1 : fderiv ℝ (spaceMollify ρ E r) = spaceMollifyDeriv ρ DE r :=
    funext fun x => (h1.hasFDerivAt r x).fderiv
  refine ⟨(h4 r).of_le (by norm_num), fun x => ?_, fun x => ?_⟩
  · rw [e1]; exact h3 r x
  · rw [e1, (h5 r x).fderiv]; exact h9 r x

/-- `clipTerm_C2` applied to the mollified field `E_ρ = spaceMollify ρ E`, with `B₁ = B`,
`B₂ = B ∫ ‖Dρ‖`. -/
theorem clipTerm_C2_spaceMollify {ψ : Space → ℝ} {ξ : ℝ → ℝ} (hψ : IsRadialMollifier ψ)
    (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a) {β₀ β₁ : ℝ} (hβ₀ : 0 < β₀) (N : ℕ)
    (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) (hE : IsC1SpaceField E DE) {M B : ℝ}
    (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) :
    ∃ C₁ C₂ : ℝ, ∀ (b : ℝ → ℝ) (s : ℝ) (i : Fin N), β₀ ≤ b s → b s ≤ β₁ →
      ContDiff ℝ 2 (fun x : Cfg N => clipTerm ψ ξ a b (spaceMollify ρ E) N s x i) ∧
        (∀ x, ‖clipTerm ψ ξ a b (spaceMollify ρ E) N s x i‖ ≤ 2 * β₁) ∧
        (∀ x, ‖fderiv ℝ (fun x : Cfg N => clipTerm ψ ξ a b (spaceMollify ρ E) N s x i) x‖ ≤ C₁) ∧
        ∀ x, ‖fderiv ℝ (fderiv ℝ (fun x : Cfg N => clipTerm ψ ξ a b (spaceMollify ρ E) N s x i)) x‖
          ≤ C₂ := by
  obtain ⟨C₁, C₂, h⟩ := clipTerm_C2 hψ hξ ha hβ₀ (β₁ := β₁) B (B * ∫ t, ‖fderiv ℝ ρ t‖) N
  refine ⟨C₁, C₂, fun b s i hb0 hb1 => ?_⟩
  obtain ⟨k1, k2, k3⟩ := spaceMollify_fderiv_hyps hρ hρc hρ0 hρ1 hE hM hB s
  exact h b (spaceMollify ρ E) s i hb0 hb1 k1 k2 k3

/-- A continuous positive function on `[0, T]` is bounded above and below by positive constants. -/
theorem exists_two_sided_bounds_Icc {b : ℝ → ℝ} (hb : Continuous b) {T : ℝ}
    (hpos : ∀ s ∈ Icc (0 : ℝ) T, 0 < b s) :
    ∃ β₀ β₁ : ℝ, 0 < β₀ ∧ ∀ s ∈ Icc (0 : ℝ) T, β₀ ≤ b s ∧ b s ≤ β₁ := by
  rcases (Icc (0 : ℝ) T).eq_empty_or_nonempty with h | hne
  · exact ⟨1, 1, one_pos, fun s hs => absurd hs (h ▸ notMem_empty s)⟩
  · obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hb.continuousOn
    obtain ⟨s₁, hs₁, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hb.continuousOn
    exact ⟨b s₀, b s₁, hpos s₀ hs₀, fun s hs => ⟨hmin hs, hmax hs⟩⟩

end TerminalFieldCoulomb.Hierarchy
