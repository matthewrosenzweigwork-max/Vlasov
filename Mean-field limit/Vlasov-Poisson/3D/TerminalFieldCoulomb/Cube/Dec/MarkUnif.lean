import Mathlib
import TerminalFieldCoulomb.Cube.Dec.Defs
import TerminalFieldCoulomb.Cube.Dec.PresFlowUnif
import TerminalFieldCoulomb.Cube.CubeMarkEstimates

/-!
# Test-side lemmas for the decoupled cube chain, f₀-uniform (A92 refactor, STAGE 2b; A90(B))

Decoupled (test mollifier `φ`, profile `cubeGpD`, centering `cubeM0D`) and f₀-uniform versions of
`cubeGp_hasFDerivAt_vel_le`, `cubeGp_fderiv_vel_le` (i0a), `cubeExpMark_ratio_le(_cube)` (i0c),
`cube_mark_estimates` (i7, items 1–6), plus the measurability (i0b) and `cube_presTransition_mark`
forms at `cubeGpD`.

f₀-dependence EXPOSED: every constant is chosen before `f₀`, `Ω`, `P`, `Bm`, `ν`, `ρ`, `E`, `a`, `t`,
`x`, `ℓ`, `d`, `u`, `q` and depends only on `T`, the support radius `R` and sup bound `c` of `f₀`
(`∀ z, f₀ z ≤ c`, `∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R`), the test mollifier `φ`, `M`, `B`.
`cubeExpMark_ratio_le_unif`'s `Ch` depends on `φ` only.  Nothing beyond `IsAdmissibleDatum f₀`
(qualitative: nonnegativity, `C¹`, compact support, `∫ f₀ = 1`) is used.  The profile `cubeGpD` is
definitionally the registered `cubeGp` with `φ` in the mollifier slot, so these statements at
`φ = ψ` are the registered ones with the additional f₀-uniformity.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Potential

universe u

set_option maxHeartbeats 1600000 in
/-- **Genuine velocity derivative of `cubeGpD`, f₀-uniform** (the corresponding source passage): the constant `C` depends only
on `T, R, c, φ, M, B` (before `f₀, Ω, P, Bm, ν, ρ, E, a, t, x, ℓ, s, z`). -/
theorem cubeGp_hasFDerivAt_vel_le_unif {T : ℝ} (R c : ℝ) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) (M B : ℝ) (hB : 0 ≤ B) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → (∀ z, f₀ z ≤ c) →
      (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1, ∀ (ρ : Space → ℝ)
      (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space),
      IsC1SpaceField (spaceMollify ρ E) DE →
      (∀ r x, ‖spaceMollify ρ E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3), ∀ s ∈ Icc 0 t,
        ∀ z : Phase1, ∃ D : Phase1 →L[ℝ] ℝ,
          HasFDerivAt (cubeGpD P Bm ν ρ E φ a x ℓ t s) D z ∧
          ∀ c' : Space, |D ((0 : Space), c')| ≤ C * (t - s) * (a ^ 3)⁻¹ * ‖c'‖ := by
  obtain ⟨C, hC0, hC⟩ := cube_prescribed_flow_bounds_unif.{u} (T := T) R c hφ M B hB
  obtain ⟨Ch, hCh0, hCh⟩ := testH_C2 hφ
  refine ⟨C, hC0, ?_⟩
  intro f₀ hf₀ hcf hRf Ω _ P _ Bm hBm ν hν ρ E DE hE hM hDE a ha ha1 t ht x ℓ s hs z
  simp only [cubeGpD_eq_cubeGp]
  obtain ⟨hCh2, hb0, hb1, hb2⟩ := hCh a ha x ℓ
  have hst : s ≤ t := hs.2
  obtain ⟨D, hD⟩ := hasFDerivAt_presTransition P Bm hBm ν hE hB hDE (φ := testH φ a x ℓ)
    (hCh2.of_le (by norm_num)) hb0 (fun w => hb1 w) hst (toPhaseL z)
  have hvg := ((hC hf₀ hcf hRf P Bm hBm ν hν (spaceMollify ρ E) DE hE hM hDE a ha ha1 t ht x ℓ).1 s hs).1
    (toPhaseL z)
  refine ⟨D.comp toPhaseL, ?_, fun c => ?_⟩
  · exact hD.comp z toPhaseL.hasFDerivAt
  · have h1 : HasFDerivAt (fun v => presTransition P Bm ν (spaceMollify ρ E) s t (testH φ a x ℓ)
        (phase (toPhaseL z).pos v)) (D.comp Analytic.phaseDv) (toPhaseL z).vel := by
      have hz : phase (toPhaseL z).pos (toPhaseL z).vel = toPhaseL z := rfl
      have hD' : HasFDerivAt (presTransition P Bm ν (spaceMollify ρ E) s t (testH φ a x ℓ)) D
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

/-- The `fderiv` form of `cubeGp_hasFDerivAt_vel_le_unif`: the hypothesis `hGv` of
`abs_cubeCompSrc_le_ae` with `Gv = C τ a⁻³`, `C` depending only on `T, R, c, φ, M, B`. -/
theorem cubeGp_fderiv_vel_le_unif {T : ℝ} (R c : ℝ) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) (M B : ℝ) (hB : 0 ≤ B) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → (∀ z, f₀ z ≤ c) →
      (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1, ∀ (ρ : Space → ℝ)
      (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space),
      IsC1SpaceField (spaceMollify ρ E) DE →
      (∀ r x, ‖spaceMollify ρ E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3), ∀ s ∈ Icc 0 t,
        ∀ (z : Phase1) (c' : Space),
          |fderiv ℝ (cubeGpD P Bm ν ρ E φ a x ℓ t s) z ((0 : Space), c')| ≤
            C * (t - s) * (a ^ 3)⁻¹ * ‖c'‖ := by
  obtain ⟨C, hC0, hC⟩ := cubeGp_hasFDerivAt_vel_le_unif.{u} (T := T) R c hφ M B hB
  refine ⟨C, hC0, ?_⟩
  intro f₀ hf₀ hcf hRf Ω _ P _ Bm hBm ν hν ρ E DE hE hM hDE a ha ha1 t ht x ℓ s hs z c
  obtain ⟨D, hD, hb⟩ := hC hf₀ hcf hRf P Bm hBm ν hν ρ E DE hE hM hDE a ha ha1 t ht x ℓ s hs z
  rw [hD.fderiv]
  exact hb c

/-- **i0b, decoupled**: `velGrad (u s)` is `AEMeasurable` for the profile of the test mollifier `φ`.
(The registered lemma is generic in the mollifier; this is its `cubeGpD` form.) -/
theorem aemeasurable_velGrad_cubeGpD {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Bm : ℝ≥0 → Ω → Space) (hBm : IsBrownian3 P Bm) (ν : ℝ) (ρ : Space → ℝ)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField (spaceMollify ρ E) DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3) {s t : ℝ}
    (hst : s ≤ t) (μ : Measure Phase) :
    AEMeasurable (velGrad (presTransition P Bm ν (spaceMollify ρ E) s t (testH φ a x ℓ))) μ :=
  aemeasurable_velGrad_cubeGp hφ P Bm hBm ν ρ hE hB hDE ha x ℓ hst μ

/-- **Decoupled `cube_presTransition_mark`**: the registered lemma is generic in the mollifier
(`ψ` occurs only in `testH ψ`), so it holds at `χ := φ` verbatim; recorded here at `cubeGpD`. -/
theorem cube_presTransition_mark_D {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {ρ : Space → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (hB0 : 0 ≤ B)
    {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3) {t : ℝ} (ht : 0 < t)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Bm : ℝ≥0 → Ω → Space) (hBm : IsBrownian3 P Bm) {ν : ℝ} (hν : 0 ≤ ν) :
    HRS.IsC12On t univ (cubeGpD P Bm ν ρ E φ a x ℓ t) ∧
      IsBackwardSol t ν (spaceMollify ρ E) (cubeGpD P Bm ν ρ E φ a x ℓ t) ∧
      ∃ Bg : ℝ, (∀ s ∈ Icc 0 t, ∀ z, |cubeGpD P Bm ν ρ E φ a x ℓ t s z| ≤ Bg) ∧
        ∀ s ∈ Icc 0 t, ∀ z, ‖fderiv ℝ (cubeGpD P Bm ν ρ E φ a x ℓ t s) z‖ ≤ Bg :=
  cube_presTransition_mark hφ hρ hρc hρ0 hρ1 hE hM hB hB0 ha x ℓ ht P Bm hBm hν

set_option maxHeartbeats 1600000 in
/-- **i0c, f₀-uniform and decoupled** (the corresponding source passage): the mark `w = e^{d(u-m₀)}` of the profile
`u = cubeGpD` (test mollifier `φ`) satisfies `e^{-2δ} ≤ w ≤ e^{2δ}` whenever `|d| C_h a⁻² ≤ δ`.
`C_h` depends only on `φ` (before `f₀`; `f₀` enters only through `∫ f₀ = 1`, `f₀ ≥ 0`). -/
theorem cubeExpMark_ratio_le_unif {φ : Space → ℝ} (hφ : IsRadialMollifier φ) :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ (ν : ℝ)
      (ρ : Space → ℝ) (E : ℝ → Space → Space), IsLipSpaceField (spaceMollify ρ E) →
      ∀ a : ℝ, 0 < a → ∀ (t : ℝ) (x : Space) (ℓ : Fin 3) (d m0 δ : ℝ),
        |d| * (Ch * (a ^ 2)⁻¹) ≤ δ →
        m0 = cubeM0D f₀ P Bm ν ρ E φ a x ℓ t →
        ∀ (s : ℝ) (z : Phase1),
          Real.exp (-(2 * δ)) ≤ cubeExpMark d m0 (cubeGpD P Bm ν ρ E φ a x ℓ t) s z ∧
          cubeExpMark d m0 (cubeGpD P Bm ν ρ E φ a x ℓ t) s z ≤ Real.exp (2 * δ) := by
  obtain ⟨Ch, hCh0, hCh⟩ := testH_C2 hφ
  refine ⟨Ch, hCh0, ?_⟩
  intro f₀ hf₀ Ω _ P _ Bm hBm ν ρ E hE a ha t x ℓ d m0 δ hd hm0 s z
  obtain ⟨hCh2, hb0, hb1, hb2⟩ := hCh a ha x ℓ
  have hub : ∀ s' (z' : Phase), |presTransition P Bm ν (spaceMollify ρ E) s' t (testH φ a x ℓ) z'| ≤
      Ch * (a ^ 2)⁻¹ := fun s' z' => by
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => testH φ a x ℓ (presFlow (spaceMollify ρ E) (noisePath Bm ν ω) s' z' t))
      (C := Ch * (a ^ 2)⁻¹)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb0 _)
    simpa [presTransition] using this
  have hm : |m0| ≤ Ch * (a ^ 2)⁻¹ := by
    rw [hm0]
    exact abs_integral_f0_mul_le hf₀
      (continuous_presTransition_initial hBm ν hE hCh2.continuous hb0 0 t) (hub 0)
  exact cubeExpMark_two_sided_le (g := cubeGpD P Bm ν ρ E φ a x ℓ t) (hub s _) hm hd


/-- **i0c at the cube scales, f₀-uniform and decoupled** (the corresponding source passage): `a = aC N ν`,
`d = ± dC N ν`, `|d| a⁻² = e^{-7L/8}`: `e^{-2 C_h e^{-7L/8}} ≤ w ≤ e^{2 C_h e^{-7L/8}}`,
`C_h` depending only on `φ`. -/
theorem cubeExpMark_ratio_le_cube_unif {φ : Space → ℝ} (hφ : IsRadialMollifier φ) :
    ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ (N : ℕ) (ν : ℝ),
      1 ≤ N → ∀ (ρ : Space → ℝ) (E : ℝ → Space → Space), IsLipSpaceField (spaceMollify ρ E) →
      ∀ (t : ℝ) (x : Space) (ℓ : Fin 3) (d m0 : ℝ), (d = dC N ν ∨ d = -dC N ν) →
        m0 = cubeM0D f₀ P Bm ν ρ E φ (aC N ν) x ℓ t →
        ∀ (s : ℝ) (z : Phase1),
          Real.exp (-(2 * (Ch * Real.exp (-(7 * Lc N ν / 8))))) ≤
            cubeExpMark d m0 (cubeGpD P Bm ν ρ E φ (aC N ν) x ℓ t) s z ∧
          cubeExpMark d m0 (cubeGpD P Bm ν ρ E φ (aC N ν) x ℓ t) s z ≤
            Real.exp (2 * (Ch * Real.exp (-(7 * Lc N ν / 8)))) := by
  obtain ⟨Ch, hCh0, H⟩ := cubeExpMark_ratio_le_unif.{u} hφ
  refine ⟨Ch, hCh0, ?_⟩
  intro f₀ hf₀ Ω _ P _ Bm hBm N ν hN ρ E hE t x ℓ d m0 hd hm0 s z
  refine H hf₀ P Bm hBm ν ρ E hE (aC N ν) (aC_pos hN) t x ℓ d m0
    (Ch * Real.exp (-(7 * Lc N ν / 8))) ?_ hm0 s z
  have := abs_d_mul_inv_sq (N := N) (ν := ν) hN hd
  calc |d| * (Ch * (aC N ν ^ 2)⁻¹) = Ch * (|d| * (aC N ν ^ 2)⁻¹) := by ring
    _ ≤ Ch * Real.exp (-(7 * Lc N ν / 8)) := le_of_eq (by rw [this])

set_option maxHeartbeats 1600000 in
set_option maxSynthPendingDepth 4 in
/-- **Estimates of the cube mark at one time, decoupled and f₀-uniform** (the corresponding source passage): the test
mollifier is `φ` (profile `cubeGpD`, centering `cubeM0D`), the constants `CG, CP, Ch ≥ 0` are chosen
BEFORE `f₀` and depend only on `T, R, c, φ, M, B` (`R` support radius, `c` sup bound of `f₀`).
Conclusions as in `cube_mark_estimates`: `0 ≤ w ≤ e²`; `|∂_v g| ≤ CG τ a⁻³`; `A₁`-bound for
`∇_u w`; `‖∇_u w‖_{L^p(σ)}` and `‖S‖_{L^p(σ)}` bounds with `CP`; measurability and sign of
`S = cubeExpSrc`. -/
theorem cube_mark_estimates_unif {T : ℝ} (R c : ℝ) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ CG CP Ch : ℝ, 0 ≤ CG ∧ 0 ≤ CP ∧ 0 ≤ Ch ∧ ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ →
      (∀ z, f₀ z ≤ c) → (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ R) →
      ∀ {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
      (Bm : ℝ≥0 → Ω₂ → Space), IsBrownian3 P₂ Bm → ∀ ν ∈ Icc (0 : ℝ) 1, ∀ (ρ : Space → ℝ)
      (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space),
      ContDiff ℝ 2 ρ → HasCompactSupport ρ → (∀ y, 0 ≤ ρ y) → ∫ y, ρ y = 1 →
      IsC1SpaceField E DE → (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, 0 < t → ∀ (x : Space) (ℓ : Fin 3) (d m0 : ℝ),
      m0 = cubeM0D f₀ P₂ Bm ν ρ E φ a x ℓ t →
      |d| * (Ch * (a ^ 2)⁻¹) ≤ 1 → ∀ u ∈ Icc 0 t, ∀ q : ℝ, 1 < q →
        HRS.IsC12On t univ (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) ∧
        Continuous (fderiv ℝ (cubeGpD P₂ Bm ν ρ E φ a x ℓ t u)) ∧
        (∀ z, 0 ≤ cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u z ∧
          cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u z ≤ Real.exp 2) ∧
        (∀ (z : Phase1) (c : Space),
          |fderiv ℝ (cubeGpD P₂ Bm ν ρ E φ a x ℓ t u) z ((0 : Space), c)| ≤
            CG * (t - u) * (a ^ 3)⁻¹ * ‖c‖) ∧
        (∀ z, velDerivNorm (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u) z ≤
          |d| * Real.exp 2 * (CG * (t - u) * (a ^ 3)⁻¹)) ∧
        (∫⁻ z : Phase, ‖velGradVec (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u)
            (WithLp.ofLp z)‖ₑ ^ (q / (q - 1)) * ENNReal.ofReal (Comparison.sigmaW z) ≤
          ENNReal.ofReal (|d| * Real.exp 2 * (CP * (t - u) * a ^ (-3 / q) * Real.log (2 / a))) ^
            (q / (q - 1))) ∧
        Measurable (cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u) ∧
        (∀ z, 0 ≤ cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u z) ∧
        (∫⁻ z : Phase, ‖cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u (WithLp.ofLp z)‖ₑ ^
            (q / (q - 1)) * ENNReal.ofReal (Comparison.sigmaW z) ≤
          ENNReal.ofReal (ν * d ^ 2 * Real.exp 2 *
            (CP * (t - u) ^ 2 * a ^ (-3 - 3 / q) * Real.log (2 / a))) ^ (q / (q - 1))) := by
  obtain ⟨CG, hCG0, hCG⟩ := cubeGp_fderiv_vel_le_unif.{u} (T := T) R c hφ M B hB
  obtain ⟨CP, hCP0, hCP⟩ := cube_prescribed_flow_lq_bounds_unif.{u} (T := T) R c hφ M B hB
  obtain ⟨Ch, hCh0, hCh⟩ := cubeExpMark_ratio_le_unif.{u} hφ
  refine ⟨CG, CP, Ch, hCG0, hCP0, hCh0, ?_⟩
  intro f₀ hf₀ hcf hRf Ω₂ _ P₂ _ Bm hBm ν hν ρ E DE hρ hρc hρ0 hρ1 hE hM hDE a ha ha1 t ht ht0 x ℓ d m0 hm0 hd
    u hu q hq
  obtain ⟨m1, m2, m3, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hDE
  obtain ⟨hg12, -, -⟩ := cube_presTransition_mark hφ hρ hρc hρ0 hρ1 hE hM hDE hB ha x ℓ ht0 P₂ Bm
    hBm hν.1
  have hg : HRS.IsC12On t univ (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) := hg12
  have hDg : Continuous (fderiv ℝ (cubeGpD P₂ Bm ν ρ E φ a x ℓ t u)) :=
    isC12On_continuous_fderiv_slice hg hu
  have hrat := hCh hf₀ P₂ Bm hBm ν ρ E m1.toIsLipSpaceField a ha t x ℓ d m0 1 (by simpa using hd) hm0
  have hw : ∀ z, 0 ≤ cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u z ∧
      cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u z ≤ Real.exp 2 := fun z =>
    ⟨(Real.exp_pos _).le, by simpa using (hrat u z).2⟩
  have hGv := hCG hf₀ hcf hRf P₂ Bm hBm ν hν ρ E (spaceMollifyDeriv ρ DE) m1 m2 m3 a ha ha1 t ht x ℓ u hu
  have hts : 0 ≤ t - u := by linarith [hu.2]
  have hGvc : ∀ (z : Phase1) (c : Space),
      |fderiv ℝ (cubeGpD P₂ Bm ν ρ E φ a x ℓ t u) z ((0 : Space), c)| ≤
        CG * (t - u) * (a ^ 3)⁻¹ * ‖c‖ := fun z c => hGv z c
  have hGv0 : 0 ≤ CG * (t - u) * (a ^ 3)⁻¹ := by positivity
  have hVg : ∀ z, velDerivNorm (cubeGpD P₂ Bm ν ρ E φ a x ℓ t u) z ≤ CG * (t - u) * (a ^ 3)⁻¹ :=
    fun z => velDerivNorm_le_of_vel_bound hGv0 (hGvc z)
  have hVw : ∀ z, velDerivNorm (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u) z ≤
      |d| * Real.exp 2 * velDerivNorm (cubeGpD P₂ Bm ν ρ E φ a x ℓ t u) z := fun z => by
    rw [velDerivNorm_cubeExpMark hg hu z]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw z).2 (abs_nonneg _))
      (norm_nonneg _)
  have hp0 : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
  obtain ⟨hL1, hL2⟩ := hCP hf₀ hcf hRf P₂ Bm hBm ν hν (spaceMollify ρ E) (spaceMollifyDeriv ρ DE) m1 m2 m3 a ha
    ha1 t ht x ℓ u hu q hq
  have hF : ∀ z : Phase, velDerivNorm (cubeGpD P₂ Bm ν ρ E φ a x ℓ t u) (WithLp.ofLp z) ≤
      velGrad (presTransition P₂ Bm ν (spaceMollify ρ E) u t (testH φ a x ℓ)) z := fun z =>
    velDerivNorm_comp_toPhaseL_le
      (presTransition P₂ Bm ν (spaceMollify ρ E) u t (testH φ a x ℓ)) (WithLp.ofLp z)
  have hY0 : ∀ z : Phase, 0 ≤ velGrad (presTransition P₂ Bm ν (spaceMollify ρ E) u t
      (testH φ a x ℓ)) z := fun z => norm_nonneg _
  have hKd : 0 ≤ |d| * Real.exp 2 := by positivity
  refine ⟨hg, hDg, hw, hGvc, fun z => (hVw z).trans (mul_le_mul_of_nonneg_left (hVg z) hKd), ?_,
    ?_, fun z => ?_, ?_⟩
  · have := lintegral_rpow_mul_le_of_le hp0 hKd (A := fun z : Phase =>
      velDerivNorm (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u) (WithLp.ofLp z))
      (Y := fun z => velGrad (presTransition P₂ Bm ν (spaceMollify ρ E) u t (testH φ a x ℓ)) z)
      hY0 (fun z => (hVw _).trans (mul_le_mul_of_nonneg_left (hF z) hKd)) hL1
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · refine lintegral_congr fun z => ?_
      rw [← ofReal_norm, norm_velGradVec]; rfl
    · congr 2
  · have hc : ∀ c : Fin 3, Continuous fun z => fderiv ℝ (cubeGpD P₂ Bm ν ρ E φ a x ℓ t u) z
        (velUnit1 c) := fun c => hDg.clm_apply continuous_const
    have hcont : Continuous (cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u) := by
      have hgc := isC12On_continuous_slice hg hu
      unfold cubeExpSrc cubeExpMark
      exact (continuous_const.mul (continuous_finsetSum _ fun c _ => (hc c).pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul (hgc.sub continuous_const)))
    exact hcont.measurable
  · have := hν.1
    unfold cubeExpSrc cubeExpMark
    positivity
  · have hS0 : ∀ z, 0 ≤ cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u z := fun z => by
      have := hν.1
      unfold cubeExpSrc cubeExpMark
      positivity
    have hKS : 0 ≤ ν * d ^ 2 * Real.exp 2 := by have := hν.1; positivity
    have hpt : ∀ z : Phase, cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u (WithLp.ofLp z) ≤
        ν * d ^ 2 * Real.exp 2 * velGrad (presTransition P₂ Bm ν (spaceMollify ρ E) u t
          (testH φ a x ℓ)) z ^ 2 := fun z => by
      have hV := pow_le_pow_left₀ (norm_nonneg _) (hF z) 2
      have hs := sum_sq_fderiv_velUnit1 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t u) (WithLp.ofLp z)
      have hν0 := hν.1
      unfold cubeExpSrc
      rw [hs]
      have h1 := hw (WithLp.ofLp z)
      have hnd : 0 ≤ ν * d ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left (mul_le_mul hV h1.2 h1.1 (sq_nonneg _)) hnd
      calc ν * d ^ 2 * velDerivNorm (cubeGpD P₂ Bm ν ρ E φ a x ℓ t u) (WithLp.ofLp z) ^ 2 *
            cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u (WithLp.ofLp z)
          = ν * d ^ 2 * (velDerivNorm (cubeGpD P₂ Bm ν ρ E φ a x ℓ t u) (WithLp.ofLp z) ^ 2 *
            cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u (WithLp.ofLp z)) := by ring
        _ ≤ _ := this.trans (le_of_eq (by ring))
    have := lintegral_rpow_mul_le_of_le hp0 hKS (A := fun z : Phase =>
      cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ t) u (WithLp.ofLp z))
      (Y := fun z => velGrad (presTransition P₂ Bm ν (spaceMollify ρ E) u t (testH φ a x ℓ)) z ^ 2)
      (fun z => sq_nonneg _) hpt hL2
    refine le_trans (le_of_eq ?_) this
    refine lintegral_congr fun z => ?_
    rw [Real.enorm_eq_ofReal (hS0 _)]; rfl

end TerminalFieldCoulomb.Cube
