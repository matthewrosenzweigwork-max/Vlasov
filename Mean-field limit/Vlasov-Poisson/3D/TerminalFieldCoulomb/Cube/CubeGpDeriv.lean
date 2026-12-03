import Mathlib
import TerminalFieldCoulomb.Cube.CubeLqFamily
import TerminalFieldCoulomb.Cube.CubePresFlowBounds

/-!
# Velocity derivative of the cube compensator profile `cubeGp` (A84 5c, i0a; the corresponding source passage)

`cubeGp_hasFDerivAt_vel_le`: for the concrete profile `u(s) = P_{s,t} h` (`cubeGp ... t`), at every
`s ∈ [0,t]` and every phase point the profile has a genuine Fréchet derivative `D`
(`hasFDerivAt_presTransition`) with `|D (0,c)| ≤ C (t-s) a⁻³ ‖c‖`, `C` the constant of
`cube_prescribed_flow_bounds` (`‖∇_v u‖_∞ ≤ Cτa⁻³`). `cubeGp_fderiv_vel_le` is the `fderiv` form
(the hypothesis `hGv` of `abs_cubeCompSrc_le_ae`).
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential
  TerminalFieldCoulomb.Prescribed

universe u

set_option maxHeartbeats 1600000 in
/-- **Genuine velocity derivative of `cubeGp`** (the corresponding source passage): constant `C` before `Ω, P, Bm, ν, ρ, E, a,
t, x, ℓ, s, z`; the field `spaceMollify ρ E` is any `C¹` field with `‖·‖ ≤ M`, `‖D·‖ ≤ B`. -/
theorem cubeGp_hasFDerivAt_vel_le {T : ℝ} {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1, ∀ (ρ : Space → ℝ)
      (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space),
      IsC1SpaceField (spaceMollify ρ E) DE →
      (∀ r x, ‖spaceMollify ρ E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3), ∀ s ∈ Icc 0 t,
        ∀ z : Phase1, ∃ D : Phase1 →L[ℝ] ℝ,
          HasFDerivAt (cubeGp P Bm ν ρ E χ a x ℓ t s) D z ∧
          ∀ c : Space, |D ((0 : Space), c)| ≤ C * (t - s) * (a ^ 3)⁻¹ * ‖c‖ := by
  obtain ⟨C, hC0, hC⟩ := cube_prescribed_flow_bounds.{u} hf₀ hχ M B hB
  obtain ⟨Ch, hCh0, hCh⟩ := testH_C2 hχ
  refine ⟨C, hC0, ?_⟩
  intro Ω _ P _ Bm hBm ν hν ρ E DE hE hM hDE a ha ha1 t ht x ℓ s hs z
  obtain ⟨hCh2, hb0, hb1, hb2⟩ := hCh a ha x ℓ
  have hst : s ≤ t := hs.2
  obtain ⟨D, hD⟩ := hasFDerivAt_presTransition P Bm hBm ν hE hB hDE (φ := testH χ a x ℓ)
    (hCh2.of_le (by norm_num)) hb0 (fun w => hb1 w) hst (toPhaseL z)
  have hvg := ((hC P Bm hBm ν hν (spaceMollify ρ E) DE hE hM hDE a ha ha1 t ht x ℓ).1 s hs).1
    (toPhaseL z)
  refine ⟨D.comp toPhaseL, ?_, fun c => ?_⟩
  · exact hD.comp z toPhaseL.hasFDerivAt
  · have h1 : HasFDerivAt (fun v => presTransition P Bm ν (spaceMollify ρ E) s t (testH χ a x ℓ)
        (phase (toPhaseL z).pos v)) (D.comp Analytic.phaseDv) (toPhaseL z).vel := by
      have hz : phase (toPhaseL z).pos (toPhaseL z).vel = toPhaseL z := rfl
      have hD' : HasFDerivAt (presTransition P Bm ν (spaceMollify ρ E) s t (testH χ a x ℓ)) D
          (phase (toPhaseL z).pos (toPhaseL z).vel) := by
        rw [hz]; exact hD
      exact hD'.comp _ (Analytic.hasFDerivAt_phase_snd _ _)
    unfold velGrad at hvg
    rw [h1.fderiv] at hvg
    have h2 := (D.comp Analytic.phaseDv).le_opNorm c
    rw [Real.norm_eq_abs] at h2
    have e : (D.comp toPhaseL) ((0 : Space), c) = (D.comp Analytic.phaseDv) c := by
      simp only [ContinuousLinearMap.comp_apply]
      congr 1
    rw [e]
    exact h2.trans (mul_le_mul_of_nonneg_right hvg (norm_nonneg c))

/-- The `fderiv` form of `cubeGp_hasFDerivAt_vel_le`: the hypothesis `hGv` of
`abs_cubeCompSrc_le_ae` with `Gv = C τ a⁻³`. -/
theorem cubeGp_fderiv_vel_le {T : ℝ} {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1, ∀ (ρ : Space → ℝ)
      (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space),
      IsC1SpaceField (spaceMollify ρ E) DE →
      (∀ r x, ‖spaceMollify ρ E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3), ∀ s ∈ Icc 0 t,
        ∀ (z : Phase1) (c : Space),
          |fderiv ℝ (cubeGp P Bm ν ρ E χ a x ℓ t s) z ((0 : Space), c)| ≤
            C * (t - s) * (a ^ 3)⁻¹ * ‖c‖ := by
  obtain ⟨C, hC0, hC⟩ := cubeGp_hasFDerivAt_vel_le.{u} hf₀ hχ M B hB (T := T)
  refine ⟨C, hC0, ?_⟩
  intro Ω _ P _ Bm hBm ν hν ρ E DE hE hM hDE a ha ha1 t ht x ℓ s hs z c
  obtain ⟨D, hD, hb⟩ := hC P Bm hBm ν hν ρ E DE hE hM hDE a ha ha1 t ht x ℓ s hs z
  rw [hD.fderiv]
  exact hb c

/-- If `F` is differentiable everywhere then `velGrad F` is measurable (`velGrad F z` is the norm of
`(DF z) ∘ ∂_v phase`). -/
theorem measurable_velGrad_of_differentiable {F : Phase → ℝ} (hF : Differentiable ℝ F) :
    Measurable (velGrad F) := by
  have e : velGrad F = fun z => ‖(fderiv ℝ F z).comp Analytic.phaseDv‖ := by
    funext z
    have hz : phase z.pos z.vel = z := rfl
    have h1 : HasFDerivAt (fun v => F (phase z.pos v)) ((fderiv ℝ F z).comp Analytic.phaseDv)
        z.vel := by
      have hD' : HasFDerivAt F (fderiv ℝ F z) (phase z.pos z.vel) := by
        rw [hz]; exact (hF z).hasFDerivAt
      exact hD'.comp _ (Analytic.hasFDerivAt_phase_snd _ _)
    unfold velGrad
    rw [h1.fderiv]
  rw [e]
  have hc : Continuous fun L : Phase →L[ℝ] ℝ => ‖L.comp Analytic.phaseDv‖ :=
    continuous_norm.comp (continuous_id.clm_comp continuous_const)
  exact hc.measurable.comp (measurable_fderiv ℝ F)

set_option maxHeartbeats 1600000 in
/-- **`velGrad (u s)` is a.e. (indeed Borel) measurable** (A83 advisory (b); the corresponding source passage before Hölder):
`u(s) = P_{s,t} h` is differentiable at every phase point for `s ≤ t`, by
`hasFDerivAt_presTransition`, for the cube test `h = testH χ a x ℓ`. -/
theorem measurable_velGrad_presTransition_testH {χ : Space → ℝ} (hχ : IsRadialMollifier χ)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Bm : ℝ≥0 → Ω → Space) (hBm : IsBrownian3 P Bm) (ν : ℝ) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3) {s t : ℝ}
    (hst : s ≤ t) :
    Measurable (velGrad (presTransition P Bm ν E s t (testH χ a x ℓ))) := by
  obtain ⟨Ch, hCh0, hCh⟩ := testH_C2 hχ
  obtain ⟨hCh2, hb0, hb1, hb2⟩ := hCh a ha x ℓ
  refine measurable_velGrad_of_differentiable fun z => ?_
  obtain ⟨D, hD⟩ := hasFDerivAt_presTransition P Bm hBm ν hE hB hDE (φ := testH χ a x ℓ)
    (hCh2.of_le (by norm_num)) hb0 (fun w => hb1 w) hst z
  exact hD.differentiableAt

/-- **i0b** `aemeasurable_velGrad_cubeGp`: for the cube profile `u(s) = P_{s,t} h` at the field
`spaceMollify ρ E`, `z ↦ velGrad (u s) z` is `AEMeasurable` for every measure on `Phase`. -/
theorem aemeasurable_velGrad_cubeGp {χ : Space → ℝ} (hχ : IsRadialMollifier χ)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Bm : ℝ≥0 → Ω → Space) (hBm : IsBrownian3 P Bm) (ν : ℝ) (ρ : Space → ℝ)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField (spaceMollify ρ E) DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3) {s t : ℝ}
    (hst : s ≤ t) (μ : Measure Phase) :
    AEMeasurable (velGrad (presTransition P Bm ν (spaceMollify ρ E) s t (testH χ a x ℓ))) μ :=
  (measurable_velGrad_presTransition_testH hχ P Bm hBm ν hE hB hDE ha x ℓ hst).aemeasurable

end TerminalFieldCoulomb.Cube
