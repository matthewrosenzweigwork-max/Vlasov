import Mathlib
import TerminalFieldCoulomb.Cube.Dec.Initial

/-!
# t-uniform initial bound `M_k(0) ≤ C e^{16R} C₀^k` (A116/A117, step (a))

`cube_initial_Mk_le_unif_T`: `cube_initial_Mk_le_unif` with the horizon `T > 0` fixed BEFORE the
constants `C, C_h`, and the terminal time `t ∈ (0, T]` quantified AFTER them.  The proof is the
reviewed per-`t` proof; `cube_initial_level_norm_le_unif` is already uniform on `Icc 0 T`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u

set_option linter.unusedVariables false in
set_option maxHeartbeats 1600000 in
/-- **`M_k(0) ≤ C e^{16R} C₀^k` for the cube marked marginal** (the corresponding source passage): for the cube data of
`cube_lq_integrated_identity_GL_smooth` (`N = k + m`, `a = aC N ν`, `d = ± dC N ν`, `t ∈ (0, T]`,
`m0 = ∫ f₀ u(0)`, `2 C_h e^{-7L/8} ≤ 1`, cube `L ≥ 0`), with `H_0 = cubeHc ..`, `φ = logWeight`
of `G_L = Φ_ζ - Φ_a`:
`(∫ (e^{φ} H_k(0))^q)^{1/q} ≤ 2 e^{C} C₀^k e^{16 R}`, `C₀ = initConstBd Lx r Mf`
(`Lx` the fixed excess-cut level of `η`), `q ≥ 1`. -/
theorem cube_initial_Mk_le_unif_T {T : ℝ} (hT : 0 < T) {Lx : ℝ} (hLx : 0 ≤ Lx) (r Mf : ℝ)
    {ψ φ : Space → ℝ} (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C Ch : ℝ, 0 ≤ C ∧ 0 ≤ Ch ∧ ∀ {t : ℝ}, 0 < t → t ≤ T → ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ → (∀ z, f₀ z ≤ Mf) →
      (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) →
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
      ∀ m0 : ℝ, m0 = cubeM0D f₀ P₂ Bm ν ρ E φ (aC (k + m) ν) x ℓ t →
      ∀ {q : ℝ}, 1 ≤ q → ∀ (ζ : ℝ), 0 < ζ → ζ < aC (k + m) ν →
      ∀ (η χ : ℝ → ℝ) (R p : ℝ), IsExcessCut η Lx → IsAcceptCut χ → 0 < R → 1 / 2 ≤ p →
      ∀ {Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m)},
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim
          (zetaAuxDrift ψ ξ ζ (aC (k + m) ν) b (spaceMollify ρ E) (k + m))
          (noiseVec (k + m) ν) (fun s => W s ω) y t) = y) →
        (∫ Z, (Real.exp (logWeight (k + m) (fun x => potentialSmooth ψ ζ x -
            potentialSmooth ψ (aC (k + m) ν) x) Z) *
          cubeHc k m t (cubeDensD P ψ φ ξ ζ (aC (k + m) ν) b ρ E ν χ η R p f₀ P₂ Bm x ℓ d t W Ψ)
            (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ (aC (k + m) ν) x ℓ t)) 0 Z) ^ q) ^ (1 / q) ≤
          2 * Real.exp C * initConstBd Lx r Mf ^ k * Real.exp (16 * R) := by
  obtain ⟨C, Ch, hC0, hCh0, H⟩ := cube_initial_level_norm_le_unif.{u} (T := T) hLx r Mf hψ hφ M B hB
  refine ⟨C, Ch, hC0, hCh0, ?_⟩
  intro t ht htT f₀ hf₀ hMf hr Ω mΩ P ℱ _ k m W hW ξ hξ b hb hbpos Ω₂ _ P₂ _ Bm hBm ρ E DE' hE hM hDE ν hN hν hν1 ha1 hL x
    ℓ d hd hsm m0 hm0 q hq ζ hζ hζa η χ R p hη hχ hR hp Ψ hΨ
  have hbound := H hf₀ hMf hr P₂ Bm hBm ρ E DE' hE hM hDE (k + m) ν hN hν hν1 ha1 hL t ⟨ht.le, htT⟩ x ℓ d hd
    hsm m0 hm0 hq ζ hζ hζa η χ R p hη hχ hR hp k (Nat.le_add_right k m)
  have hp0 : 0 ≤ p := by linarith
  have hG0 := cubeDensD_zero (φ := φ) hW hψ hξ hζ (aC_pos hN) hb hbpos hE.toIsLipSpaceField P₂ Bm x ℓ d t
    (χ := χ) (η := η) (R := R) (p := p) (f₀ := f₀) hΨ
  have hGnn : ∀ z, 0 ≤ preparedDensityPS (N := k + m) χ η R p f₀ z :=
    preparedDensityPS_nonneg hf₀ hχ hp0
  obtain ⟨-, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  have hw0 : ∀ z, 0 ≤ cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ (aC (k + m) ν) x ℓ t) 0 z :=
    fun z => (Real.exp_pos _).le
  have hint : (∫ Z, (Real.exp (logWeight (k + m) (fun x => potentialSmooth ψ ζ x -
            potentialSmooth ψ (aC (k + m) ν) x) Z) *
          cubeHc k m t (cubeDensD P ψ φ ξ ζ (aC (k + m) ν) b ρ E ν χ η R p f₀ P₂ Bm x ℓ d t W Ψ)
            (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ (aC (k + m) ν) x ℓ t)) 0 Z) ^ q) =
      levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC (k + m) ν) x) q
        (preparedDensityPS χ η R p f₀)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ (aC (k + m) ν) x ℓ t) 0) k := by
    rw [levelNormQ_eq_integral_exp_logWeight hGp0 hGnn hw0]
    simp only [cubeHc, tclamp_eq (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht.le⟩), hG0]
  rw [hint]
  exact hbound

end TerminalFieldCoulomb.Cube
