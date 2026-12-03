import Mathlib
import TerminalFieldCoulomb.Cube.ResidualUnifT
import TerminalFieldCoulomb.Cube.ResidualZero

/-!
# `t`-uniform `cube_residual` on `[0, T]` (A116/A117, final glue)
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u v

set_option linter.unusedVariables false in
set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`cube_residual_uniform`** (the corresponding source passage, `cube:residual`): the `t`-uniform form of
`cube_residual`, including the endpoint.  One constant `C` (the maximum of `2 A₀ e^T` and the
endpoint constant) and one `N`-threshold serve all `t ∈ [0, T]`; `L₀` is the maximum of the two
thresholds.  Everything else (binders, premises, `E = clampField 1 f T`, rate `e^{16R - ϑ r}`,
event `> 2r`) is as in `cube_residual`. -/
theorem cube_residual_uniform {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) :
    ∃ L₀ : ℝ, ∀ Lx : ℝ, L₀ ≤ Lx →
    ∀ {ν : ℕ → ℝ} {𝓕 : Filter ℕ}, (∀ N, 1 ≤ N → 0 < ν N) → 𝓕 ≤ atTop →
    (∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)) →
    (∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) →
    ∀ {T : ℝ}, 0 < T →
    ∀ {ψ φ : Space → ℝ}, IsRadialMollifier ψ → IsRadialMollifier φ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in 𝓕, ∀ {t : ℝ}, t ∈ Icc 0 T →
    ∀ {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    {Y₀ : Ω → PS N} (hY₀ : ∀ s : ℝ, Measurable[ℱ s] Y₀) {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (auxDrift ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N) (noiseVec N (ν N))
      Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
    (hYU : ∀ ω, ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < τ ω → Y s ω ∈ noColl N)
    {χ η : ℝ → ℝ} {R p : ℝ} (hη : IsExcessCut η Lx) (hη2 : ContDiff ℝ 2 η)
    (hχ : IsAcceptCut χ) (hχ2 : ContDiff ℝ 2 χ) (hR : 1 ≤ R)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := N) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm) (x : Space) (ℓ : Fin 3),
      P {ω | 2 * rC N (ν N) <
        |((N : ℝ)⁻¹ * ∑ j : Fin N, kernelComponent φ (aC N (ν N)) x ℓ ((Y t ω).1 j) -
            ∫ z, f t z * testH φ (aC N (ν N)) x ℓ z) -
          ∫ s in (0 : ℝ)..t, rieszT P₂ Bm (ν N) (clampField 1 f T) φ (aC N (ν N)) s t N
            (fun i => toPhaseL ((Y s ω).1 i, (Y s ω).2 i))
            (fun i => clipTerm ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N s
              (Y s ω).1 i) x ℓ|} ≤
        ENNReal.ofReal (C * Real.exp (16 * R - thetaC N (ν N) * rC N (ν N))) := by
  obtain ⟨L₁, h₁⟩ := cube_residual_T.{u, v} hf₀ hf hfs
  obtain ⟨L₂, h₂⟩ := cube_residual_zero.{u, v} hf₀ hf hfs
  refine ⟨max L₁ L₂, fun Lx hLx ν 𝓕 hpos h𝓕 hL hcond T hT ψ φ hψ hφ => ?_⟩
  obtain ⟨C₁, hC₁, e₁⟩ := h₁ Lx ((le_max_left _ _).trans hLx) hpos h𝓕 hL hcond hT hψ hφ
  obtain ⟨C₂, hC₂, e₂⟩ := h₂ Lx ((le_max_right _ _).trans hLx) hpos h𝓕 hL hcond hT hψ hφ
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, ?_⟩
  filter_upwards [e₁, e₂] with N hN₁ hN₂
  intro t ht Ω mΩ P ℱ _ W hW ξ hξ Y₀ hY₀ τ Y hY hτ hYU χ η R p hη hη2 hχ hχ2 hR hlaw Ω₂ _ P₂ _ Bm hBm
    x ℓ
  rcases ht.1.eq_or_lt with h | h
  · subst h
    refine (hN₂ hW hξ hY₀ hY hτ hYU hη hη2 hχ hχ2 hR hlaw P₂ Bm hBm x ℓ).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le)
  · refine (hN₁ h ht.2 hW hξ hY₀ hY hτ hYU hη hη2 hχ hχ2 hR hlaw P₂ Bm hBm x ℓ).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le)










end TerminalFieldCoulomb.Cube
