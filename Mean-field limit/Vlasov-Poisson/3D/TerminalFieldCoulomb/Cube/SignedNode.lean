import Mathlib
import TerminalFieldCoulomb.Cube.SignedEstimate
import TerminalFieldCoulomb.Cube.OccupationMeas
import TerminalFieldCoulomb.Prescribed.FlowMarginal

/-!
# `cube_signed_estimate` (manuscript the corresponding source passage)

"At any nonexceptional `s` for a fixed `t ∈ 𝒯_N`, the empirical average of `|cᵢ|^p` is controlled
by `D_s`": `(N⁻¹ ∑ᵢ |cᵢ|^p)^{1/p} ≤ (2C₁)^{1/p} ‖D_s‖_p + C a²`.

*Nonexceptional* is `cube_occupation`'s predicate (OccupationFinal), consumed verbatim (as in
`cube_operator_nonexceptional`): with `E = clampField 1 f T` (`= K * ρ` on `[0,T]`), `θ = φ`,
`Zᵢ = (Xᵢ, Vᵢ)`,
`¬ ∃ x, 2C₁ < N⁻¹ ∑ᵢ occU … s t φ a x (Xᵢ, Vᵢ) ∨ 2C₁ < N⁻¹ ∑ᵢ occU … s s φ a x (Xᵢ, Vᵢ)`.
Only the `A_{s,s}` half is used (via `occU_self`).  The clipped terms are
`cᵢ = clipTerm (selfConv φ) ξ a b E N s X i` (`ψ = φ * φ`, the corresponding source passage/the corresponding source passage), and
`D_s = cubeSignedD φ a N X ρ_s` (the corresponding source passage).

Constant scope: `C` (from `pres_far_field`) depends on `(φ, f, T)` only and is chosen before
`C₁`, the probability data, `a`, `s`, `t`, `b`, `N`, the phases and `p`.  `C₁` is universally
quantified: the consumer instantiates it with `cube_occupation`'s `C₁` (scope `(f₀, φ, Lx, T, ME)`),
so the is no weaker than the source statement.  `p ≥ 1` (the source uses `p ≥ 2`).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Hierarchy

universe u

/-- **`cube_signed_estimate`** (the corresponding source passage).  For the VP solution `f`, `φ` radial supported in
`B_{1/2}`, `ξ` and `T` fixed first, there is `C ≥ 0` such that for every `C₁`, every Brownian
`Bm`, `ν`, `a > 0`, `0 ≤ s ≤ t ≤ T`, `b`, `N`, phases `(Xᵢ, Vᵢ)` at time `s` for which `s` is
nonexceptional in the sense of `cube_occupation`, and every `p ≥ 1`,
`(N⁻¹ ∑ᵢ |cᵢ|^p)^{1/p} ≤ (2C₁)^{1/p} ‖D_s‖_p + C a²`. -/
theorem cube_signed_estimate {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ closedBall (0 : Space) (1 / 2)) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ C₁ : ℝ,
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ,
      ∀ a : ℝ, 0 < a → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ (b : ℝ → ℝ) (N : ℕ)
      (X V : Fin N → Space),
      (¬ ∃ x : Space,
          2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
            occU P Bm ν (clampField 1 f T) s t φ a x (X i, V i) ∨
          2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
            occU P Bm ν (clampField 1 f T) s s φ a x (X i, V i)) →
      ∀ p : ℝ, 1 ≤ p →
        ENNReal.ofReal (((N : ℝ)⁻¹ *
            ∑ i, ‖clipTerm (selfConv φ) ξ a b (clampField 1 f T) N s X i‖ ^ p) ^ (1 / p)) ≤
          ENNReal.ofReal ((2 * C₁) ^ (1 / p)) *
            eLpNorm (cubeSignedD φ a N X (spatialDensity f s)) (ENNReal.ofReal p) volume +
            ENNReal.ofReal (C * a ^ 2) := by
  rcases lt_or_ge T 0 with hT | hT
  · refine ⟨0, le_rfl, ?_⟩
    intro C₁ Ω _ P _ Bm _ ν a _ s t hs hst htT
    exfalso; linarith
  obtain ⟨DE, hE, -, -, -⟩ := vpField_isC1SpaceField hT hf hfs
  obtain ⟨C, hC0, hC⟩ := cube_signed_estimate_det hφ hφs hξ hf hfs T
  refine ⟨C, hC0, ?_⟩
  intro C₁ Ω _ P _ Bm hB ν a ha s t hs hst htT b N X V hne p hp
  push Not at hne
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans htT⟩
  have hss : ∀ y, (N : ℝ)⁻¹ * ∑ i, mollScale φ a (y - X i) ≤ 2 * C₁ := fun y => by
    have := (hne y).2
    simp only [occU_self P Bm hB ν hE.toIsLipSpaceField s φ a y, one_div] at this
    exact this
  have hMeq : (N : ℝ)⁻¹ * ∑ i, ‖clipTerm (selfConv φ) ξ a b (clampField 1 f T) N s X i‖ ^ p =
      (N : ℝ)⁻¹ * ∑ i, ‖clipTerm (selfConv φ) ξ a b (coulombField f) N s X i‖ ^ p := by
    simp only [clipTerm, clampField_of_mem hsT, one_smul]
  rw [hMeq]
  exact hC a ha s hsT b N X p hp C₁ hss

end TerminalFieldCoulomb.Cube
