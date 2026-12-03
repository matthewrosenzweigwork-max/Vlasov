import Mathlib
import TerminalFieldCoulomb.Cube.CubeConcrete
import TerminalFieldCoulomb.Cube.PathWeightForward

/-!
# Concrete forward equation with scalar potential (the corresponding source passage, the corresponding source passage; A59, A57 items 4, 5)

`pathWeighted_forward_eq_concrete` is `pathWeighted_forward_eq` for the same concrete `V` as
`cube_smooth_regularity_concrete`: `V = presPathPotential` (field `spaceMollify ρ E`, test
`testH ψ a x ℓ`, `T = t_bw`), drift `zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N`, `G₀ =
preparedDensityPS χ η R p f₀`, and `Ψ` the inverse path maps produced by `zetaAux_marginal_density`.
`hb`, `hbc` are discharged by `isLipschitzDrift_zetaAuxDrift`, `continuous_zetaAuxDrift`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Concrete forward equation** for `F_N(s) = pathWeightedDens` with `V = presPathPotential`
(`T = t_bw`), `Ψ` from `zetaAux_marginal_density`. -/
theorem pathWeighted_forward_eq_concrete
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {N : ℕ}
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (hB0 : 0 ≤ B) {ν : ℝ}
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N)
      (noiseVec N ν) Y₀ (fun _ => ⊤) Y)
    {χ η : ℝ → ℝ} {L R p : ℝ} {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) (hη : IsExcessCut η L) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hR : 0 < R) (hN : 1 ≤ N) (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := N) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → PS N → ℝ} (hf : HRS.IsC12On T univ f) {C : ℝ}
    (hfC : ∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C)
    (hDf : ∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C)
    (hG : ∀ t ∈ Icc 0 T, ∀ y,
      |genDrift T f (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N) (noiseVec N ν) t y| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
      (∀ s, 0 ≤ s → ∀ ω, MeasurePreserving (Ψ s ω) volume volume ∧
        ∀ y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N) (noiseVec N ν)
          (fun r => W r ω) y s) = y) ∧
      (∀ s, 0 ≤ s → Measurable fun q : Ω × PS N => Ψ s q.1 q.2) ∧
      ∫ z, pathWeightedDens P (preparedDensityPS (N := N) χ η R p f₀) (Ψ t)
          (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N) (noiseVec N ν)
          (presPathPotential ψ ξ a b (spaceMollify ρ E) N P₂ Bm ν (testH ψ a x ℓ) T) W d t z *
          f t z =
        (∫ z, pathWeightedDens P (preparedDensityPS (N := N) χ η R p f₀) (Ψ 0)
          (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N) (noiseVec N ν)
          (presPathPotential ψ ξ a b (spaceMollify ρ E) N P₂ Bm ν (testH ψ a x ℓ) T) W d 0 z *
          f 0 z) +
        ∫ s in Icc 0 t, ∫ z, pathWeightedDens P (preparedDensityPS (N := N) χ η R p f₀) (Ψ s)
          (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N) (noiseVec N ν)
          (presPathPotential ψ ξ a b (spaceMollify ρ E) N P₂ Bm ν (testH ψ a x ℓ) T) W d s z *
          (genDrift T f (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N) (noiseVec N ν) s z -
            d * presPathPotential ψ ξ a b (spaceMollify ρ E) N P₂ Bm ν (testH ψ a x ℓ) T s z *
              f s z) := by
  obtain ⟨m1, -, -, -, -, -, -, -, -, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨c₀, c₁, c₂, hV⟩ := pathPotential_presTransition_hyps_testH.{u} hψ hξ ha N hρ hρc
    hρ0 hρ1 hE hM hB hB0 hT hb hbpos
  obtain ⟨hVc, -, -, hV0, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField N
  have hbc := continuous_zetaAuxDrift hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField.continuous N
  have hG₀m : Measurable (preparedDensityPS (N := N) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  obtain ⟨Ψ, hΨ, hΨm, -, -, -⟩ := zetaAux_marginal_density hW hψ hξ hζ ha hb hbpos m1 (hY₀ 0) hY
    hG₀m (preparedDensityPS_nonneg hf₀ hχ hp) hlaw
  exact ⟨Ψ, fun s hs ω => ⟨(hΨ s hs ω).1, (hΨ s hs ω).2⟩, hΨm,
    pathWeighted_forward_eq hW hbL hbc hY₀ hY hG₀m (preparedDensityPS_nonneg hf₀ hχ hp) hlaw Ψ
      (fun s hs ω y => (hΨ s hs ω).2 y) (fun s hs ω => (hΨ s hs ω).1) hΨm hVc hT hV0 d hf hfC hDf
      hG ht⟩

end TerminalFieldCoulomb.Cube
