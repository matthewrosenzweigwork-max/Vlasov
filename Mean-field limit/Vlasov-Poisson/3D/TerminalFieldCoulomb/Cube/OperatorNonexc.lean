import Mathlib
import TerminalFieldCoulomb.Cube.OperatorDet
import TerminalFieldCoulomb.Cube.OccupationMeas

/-!
# `cube_operator` at nonexceptional times, in the occupation-predicate form (the corresponding source passage)

`cube_occupation` (OccupationFinal, A115) controls the Lebesgue measure of the *exceptional* times
`s ≤ t`, namely those with
`∃ x, 2C₁ < N⁻¹ ∑ᵢ occU … s t φ a x (Xᵢ, Vᵢ) ∨ 2C₁ < N⁻¹ ∑ᵢ occU … s s φ a x (Xᵢ, Vᵢ)`.
`cube_operator_nonexceptional` states `(cube:operator)` for every `s` outside that set, by
consuming the negated predicate verbatim (via `rieszWeight_toLp_eq_occU` and `occU_self`) into the
deterministic core `cube_operator_det`.  The prescribed field is `E = clampField 1 f T`, the
same in the clip, the flow and the occupation predicate; `θ = φ`; `Zᵢ = (Xᵢ, Vᵢ)`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Hierarchy

universe u

/-- **`(cube:operator)` at a nonexceptional time** (the corresponding source passage).  `f`, `φ` (radial, supported in
`B_{1/2}`), `ξ`, `T` and `C₁` are fixed first; then for every Brownian `Bm`, `ν`, `a > 0`,
`0 ≤ s ≤ t ≤ T`, `b`, `N` and phases `(Xᵢ, Vᵢ)` at time `s` for which `s` is *not* exceptional in
the sense of `cube_occupation`, and every `p ≥ 2`,
`‖T_{s,t}c‖_p ≤ C_T p (t-s)(‖D_s‖_p + a²)`, `cᵢ = clipTerm` at `s`. -/
theorem cube_operator_nonexceptional {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ closedBall (0 : Space) (1 / 2)) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    (T C₁ : ℝ) :
    ∃ CT : ℝ, 0 ≤ CT ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ,
      ∀ a : ℝ, 0 < a → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ (b : ℝ → ℝ) (N : ℕ)
      (X V : Fin N → Space),
      (¬ ∃ x : Space,
          2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
            occU P Bm ν (clampField 1 f T) s t φ a x (X i, V i) ∨
          2 * C₁ < (1 / (N : ℝ)) * ∑ i : Fin N,
            occU P Bm ν (clampField 1 f T) s s φ a x (X i, V i)) →
      ∀ p : ℝ, 2 ≤ p →
        eLpNorm (rieszTVec P Bm ν (clampField 1 f T) φ a s t N
            (fun i => WithLp.toLp 2 (X i, V i))
            (fun i => clipTerm (selfConv φ) ξ a b (clampField 1 f T) N s X i))
            (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (CT * p * (t - s)) *
            (eLpNorm (cubeSignedD φ a N X (spatialDensity f s)) (ENNReal.ofReal p) volume +
              ENNReal.ofReal (a ^ 2)) := by
  rcases lt_or_ge T 0 with hT | hT
  · refine ⟨0, le_rfl, ?_⟩
    intro Ω _ P _ Bm _ ν a _ s t hs hst htT
    exfalso; linarith
  obtain ⟨DE, hE, -, -, -⟩ := vpField_isC1SpaceField hT hf hfs
  obtain ⟨CT, hCT, h⟩ := cube_operator_det.{u} hf hfs hφ hφs hξ T C₁
  refine ⟨CT, hCT, ?_⟩
  intro Ω _ P _ Bm hB ν a ha s t hs hst htT b N X V hne p hp
  push Not at hne
  have e : (fun j => Phase.pos (WithLp.toLp 2 (X j, V j))) = X := rfl
  have hss : ∀ y, (N : ℝ)⁻¹ * ∑ i, mollScale φ a
      (y - (fun j => Phase.pos (WithLp.toLp 2 (X j, V j))) i) ≤ 2 * C₁ := fun y => by
    rw [e]
    have := (hne y).2
    simp only [occU_self P Bm hB ν hE.toIsLipSpaceField s φ a y, one_div] at this
    exact this
  have hst' : ∀ y, (N : ℝ)⁻¹ * ∑ i, rieszWeight P Bm ν (clampField 1 f T) φ a s t
      (WithLp.toLp 2 (X i, V i)) y ≤ 2 * C₁ := fun y => by
    have := (hne y).1
    simp only [← rieszWeight_toLp_eq_occU, one_div] at this
    exact this
  have key := h P Bm ν hB.1 hB.ae_continuous a ha s t hs hst htT b N
    (fun i => WithLp.toLp 2 (X i, V i)) hss hst' p hp
  rw [e] at key
  exact key

end TerminalFieldCoulomb.Cube
