import Mathlib
import TerminalFieldCoulomb.Cube.Dec.Defs
import TerminalFieldCoulomb.Cube.PathPotentialPres

/-!
# Decoupled path-potential hypotheses (A92 refactor, STAGE 3)

`pathPotential_presTransition_hyps_testHD`: `pathPotential_presTransition_hyps_testH` with the clip
mollifier `ψ` and the test mollifier `φ` independent radial mollifiers.  The constants `c₀, c₁, c₂`
do not depend on `f₀` (there is none), on `Ω, P, Bm, ν, x, ℓ`.
-/


namespace TerminalFieldCoulomb.Cube

open Set Function MeasureTheory
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

set_option maxSynthPendingDepth 4 in
/-- **Decoupled instantiation at the cube test** `h = testH φ a x ℓ` (the corresponding source passage, the corresponding source passage): the clip term of
`V = presPathPotential ψ … (testH φ a x ℓ) t` uses the drift mollifier `ψ`, the test uses the
independent radial mollifier `φ`.  With `C` of `testH_C3 hφ` and `A_k = C a^{-(k+2)}`, the constants
`c₀, c₁, c₂` are chosen before `Ω, P, Bm, ν, x, ℓ` and satisfy the hypotheses `hVm, hVc, hVC, hV0,
hV1, hV2` for every `x, ℓ`.  At `φ = ψ` it is `pathPotential_presTransition_hyps_testH`. -/
theorem pathPotential_presTransition_hyps_testHD {ψ φ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (hξ : IsClipProfile ξ) {a : ℝ} (ha : 0 < a) (N : ℕ)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B)
    (hB0 : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : NNReal → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ, ∀ (x : Space) (ℓ : Fin 3),
      Continuous (uncurry
        (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν (testH φ a x ℓ) t)) ∧
      Measurable (uncurry
        (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν (testH φ a x ℓ) t)) ∧
      (∀ σ ∈ Icc 0 t, ContDiff ℝ 2
        (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν (testH φ a x ℓ) t σ)) ∧
      (∀ σ ∈ Icc 0 t, ∀ y,
        |presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν (testH φ a x ℓ) t σ y| ≤ c₀) ∧
      (∀ σ ∈ Icc 0 t, ∀ y,
        ‖fderiv ℝ (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν (testH φ a x ℓ) t σ) y‖
          ≤ c₁) ∧
      ∀ σ ∈ Icc 0 t, ∀ y,
        ‖fderiv ℝ (fderiv ℝ
          (presPathPotential ψ ξ a b (spaceMollify ρ E) N P Bm ν (testH φ a x ℓ) t σ)) y‖ ≤ c₂ := by
  obtain ⟨C, hC0, hC⟩ := testH_C3 hφ
  obtain ⟨c₀, c₁, c₂, h⟩ := pathPotential_presTransition_hyps.{u} hψ hξ ha N hρ hρc hρ0
    hρ1 hE hM hB hB0 (C * (a ^ 2)⁻¹) (C * (a ^ 3)⁻¹) (C * (a ^ 4)⁻¹) (C * (a ^ 5)⁻¹) ht hb hbpos
  refine ⟨c₀, c₁, c₂, ?_⟩
  intro Ω _ P _ Bm hBm ν x ℓ
  exact h P Bm hBm ν (testH φ a x ℓ) (hC a ha x ℓ).1 (hC a ha x ℓ).2.1 (hC a ha x ℓ).2.2.1
    (hC a ha x ℓ).2.2.2.1 (hC a ha x ℓ).2.2.2.2

end TerminalFieldCoulomb.Cube
