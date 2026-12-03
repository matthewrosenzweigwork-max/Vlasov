import Mathlib
import TerminalFieldCoulomb.Cube.CubeInitialLevelNorm
import TerminalFieldCoulomb.Cube.CubeWeakConcrete

/-!
# `M_k(0)` for the cube family (A79 step 5b, the corresponding source passage)

`cubeDens_zero`: the cube endpoint density at `s = 0` is the prepared density.
`cube_initial_Mk_le`: `M_k(0) = ‖P_k H_k(0)‖_q = (∫ (e^{φ} H_k(0))^q)^{1/q} ≤ 2 e^{C} C₀^k e^{16R}`
for the cube marked marginal `H_k = cubeHc` and the source weight `φ = logWeight (k+m) G_L`
(`C₀ = initConstBd Lx r Mf`).
-/

namespace TerminalFieldCoulomb.Cube

open Set MeasureTheory Filter
open scoped NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u

/-- **The cube density at `s = 0` is the launch density** (the path weight is `1` at `s = 0` and
the flow is the identity). -/
theorem cubeDens_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {N : ℕ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW : HRS.IsBrownianFiltration P ℱ W) {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {ρ : Space → ℝ}
    {E : ℝ → Space → Space} (hE : IsLipSpaceField (spaceMollify ρ E)) {ν : ℝ}
    {χ η : ℝ → ℝ} {R p : ℝ} {f₀ : Phase → ℝ}
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) (Bm : NNReal → Ω₂ → Space)
    (x : Space) (ℓ : Fin 3) (d T : ℝ) {Ψ : ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N)
        (noiseVec N ν) (fun s => W s ω) y t) = y) :
    cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ 0 =
      preparedDensityPS (N := N) χ η R p f₀ := by
  funext z
  unfold cubeDens pathWeightedDens
  have hid : ∀ ω, Ψ 0 ω z = z := fun ω => by
    have h := hΨ 0 le_rfl ω z
    rwa [HRS.picardLim_of_nonpos _ (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N) _
      (hW.cont ω) (hW.zero ω) z le_rfl] at h
  simp only [hid, pathAction, intervalIntegral.integral_same, mul_zero,
    Real.exp_zero, mul_one, integral_const, probReal_univ, one_smul]

set_option maxHeartbeats 1600000 in
/-- **`M_k(0) ≤ C e^{16R} C₀^k` for the cube marked marginal** (the corresponding source passage): for the cube data of
`cube_lq_integrated_identity_GL_smooth` (`N = k + m`, `a = aC N ν`, `d = ± dC N ν`, `T ≥ 0`,
`m0 = ∫ f₀ u(0)`, `2 C_h e^{-7L/8} ≤ 1`, cube `L ≥ 0`), with `H_0 = cubeHc ..`, `φ = logWeight`
of `G_L = Φ_ζ - Φ_a`:
`(∫ (e^{φ} H_k(0))^q)^{1/q} ≤ 2 e^{C} C₀^k e^{16 R}`, `C₀ = initConstBd Lx r Mf`
(`Lx` the fixed excess-cut level of `η`), `q ≥ 1`. -/
theorem cube_initial_Mk_le {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {Lx : ℝ} (hLx : 0 ≤ Lx) {r Mf : ℝ} (hr : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) (hMf : ∀ z, f₀ z ≤ Mf)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C Ch : ℝ, 0 ≤ C ∧ 0 ≤ Ch ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
      [IsProbabilityMeasure P] (k m : ℕ) {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ}
      (hW : HRS.IsBrownianFiltration P ℱ W) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
      {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
      {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
      (Bm : ℝ≥0 → Ω₂ → Space), IsBrownian3 P₂ Bm →
      ∀ (ρ : Space → ℝ) (E : ℝ → Space → Space) (DE' : ℝ → Space → Space →L[ℝ] Space),
      IsC1SpaceField (spaceMollify ρ E) DE' →
      (∀ r x, ‖spaceMollify ρ E r x‖ ≤ M) → (∀ r x, ‖DE' r x‖ ≤ B) →
      ∀ (ν : ℝ), 1 ≤ k + m → 0 < ν → ν ≤ 1 → aC (k + m) ν < 1 → 0 ≤ Lc (k + m) ν →
      ∀ (x : Space) (ℓ : Fin 3) (d : ℝ), (d = dC (k + m) ν ∨ d = -dC (k + m) ν) →
        2 * Ch * Real.exp (-(7 * Lc (k + m) ν / 8)) ≤ 1 →
      ∀ m0 : ℝ, m0 = ∫ y, f₀ y * presTransition P₂ Bm ν (spaceMollify ρ E) 0 T
          (testH ψ (aC (k + m) ν) x ℓ) y →
      ∀ {q : ℝ}, 1 ≤ q → ∀ (ζ : ℝ), 0 < ζ → ζ < aC (k + m) ν →
      ∀ (η χ : ℝ → ℝ) (R p : ℝ), IsExcessCut η Lx → IsAcceptCut χ → 0 < R → 1 / 2 ≤ p →
      ∀ {Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m)},
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim
          (zetaAuxDrift ψ ξ ζ (aC (k + m) ν) b (spaceMollify ρ E) (k + m))
          (noiseVec (k + m) ν) (fun s => W s ω) y t) = y) →
        (∫ Z, (Real.exp (logWeight (k + m) (fun x => potentialSmooth ψ ζ x -
            potentialSmooth ψ (aC (k + m) ν) x) Z) *
          cubeHc k m T (cubeDens P ψ ξ ζ (aC (k + m) ν) b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
            (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ (aC (k + m) ν) x ℓ T)) 0 Z) ^ q) ^ (1 / q) ≤
          2 * Real.exp C * initConstBd Lx r Mf ^ k * Real.exp (16 * R) := by
  obtain ⟨C, Ch, hC0, hCh0, H⟩ := cube_initial_level_norm_le.{u} (T := T) hf₀ hLx hr hMf hψ M B hB
  refine ⟨C, Ch, hC0, hCh0, ?_⟩
  intro Ω mΩ P ℱ _ k m W hW ξ hξ b hb hbpos Ω₂ _ P₂ _ Bm hBm ρ E DE' hE hM hDE ν hN hν hν1 ha1 hL x
    ℓ d hd hsm m0 hm0 q hq ζ hζ hζa η χ R p hη hχ hR hp Ψ hΨ
  have hbound := H P₂ Bm hBm ρ E DE' hE hM hDE (k + m) ν hN hν hν1 ha1 hL T ⟨hT, le_rfl⟩ x ℓ d hd
    hsm m0 hm0 hq ζ hζ hζa η χ R p hη hχ hR hp k (Nat.le_add_right k m)
  have hp0 : 0 ≤ p := by linarith
  have hG0 := cubeDens_zero hW hψ hξ hζ (aC_pos hN) hb hbpos hE.toIsLipSpaceField P₂ Bm x ℓ d T
    (χ := χ) (η := η) (R := R) (p := p) (f₀ := f₀) hΨ
  have hGnn : ∀ z, 0 ≤ preparedDensityPS (N := k + m) χ η R p f₀ z :=
    preparedDensityPS_nonneg hf₀ hχ hp0
  obtain ⟨-, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  have hw0 : ∀ z, 0 ≤ cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ (aC (k + m) ν) x ℓ T) 0 z :=
    fun z => (Real.exp_pos _).le
  have hint : (∫ Z, (Real.exp (logWeight (k + m) (fun x => potentialSmooth ψ ζ x -
            potentialSmooth ψ (aC (k + m) ν) x) Z) *
          cubeHc k m T (cubeDens P ψ ξ ζ (aC (k + m) ν) b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
            (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ (aC (k + m) ν) x ℓ T)) 0 Z) ^ q) =
      levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC (k + m) ν) x) q
        (preparedDensityPS χ η R p f₀)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ (aC (k + m) ν) x ℓ T) 0) k := by
    rw [levelNormQ_eq_integral_exp_logWeight hGp0 hGnn hw0]
    simp only [cubeHc, tclamp_eq (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩), hG0]
  rw [hint]
  exact hbound

end TerminalFieldCoulomb.Cube
