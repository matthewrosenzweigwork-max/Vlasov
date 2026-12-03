import Mathlib
import TerminalFieldCoulomb.Cube.PathPotentialPres
import TerminalFieldCoulomb.Cube.PathWeightRegular
import TerminalFieldCoulomb.Hierarchy.PreparedC2
import TerminalFieldCoulomb.Hierarchy.AuxMarginalDensity

/-!
# Concrete consumer of `cube_smooth_regularity_marked` (the corresponding source passage, the corresponding source passage; A57 items 4, 5)

`cube_smooth_regularity_concrete_all` (the flow-inversion hypothesis on `Ψ` is at the same `s`, as in the marked lemma; all `s ∈ [0,t]`, s-uniform constants; the terminal `presPathPotential … t` kept) feeds `presPathPotential` (field `E_j = spaceMollify ρ E`, test
`φ = testH ψ a x ℓ`, `T = t`, `N = k + m`) into `cube_smooth_regularity_marked`, with the SAME mollified
field in the drift `zetaAuxDrift`, and with the concrete prepared density
`G₀ = preparedDensityPS χ η R p f₀` (`f₀ ∈ C²`, admissible).  No `V`-antecedent remains.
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
/-- **Concrete `cube_smooth_regularity` at every `s ∈ [0,t]`** (the corresponding source passage, the corresponding source passage). -/
theorem cube_smooth_regularity_concrete_all
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] (k m : ℕ)
    {W' : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (hB0 : 0 ≤ B) (ν : ℝ)
    {χ η : ℝ → ℝ} {L R p : ℝ} {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) (hf₀2 : ContDiff ℝ 2 f₀)
    (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hχ2 : ContDiff ℝ 2 χ) (hR : 0 < R) (hN : 1 ≤ k + m)
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d : ℝ) {t : ℝ} (ht : 0 ≤ t) (Bw : ℝ) (q : ℕ) :
    ∃ e₀ e₁ e₂ f₀' f₁ f₂ : ℝ, ∀ {s : ℝ}, s ∈ Icc 0 t → ∀ (Ψ : Ω → PS (k + m) ≃ₜ PS (k + m)),
      (∀ ω y, Ψ ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m))
        (noiseVec (k + m) ν) (fun s => W' s ω) y s) = y) →
      (Measurable fun r : Ω × PS (k + m) => Ψ r.1 r.2) →
      ∀ {w : Phase1 → ℝ}, Measurable w → (∀ z, |w z| ≤ Bw) →
        (ContDiff ℝ 2 (markedMarginal k m (pathWeightedDens P
            (preparedDensityPS (N := k + m) χ η R p f₀) Ψ
            (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m)) (noiseVec (k + m) ν)
            (presPathPotential ψ ξ a b (spaceMollify ρ E) (k + m) P₂ Bm ν (testH ψ a x ℓ) t)
            W' d s) w) ∧
          (∀ Zk, ‖markedMarginal k m (pathWeightedDens P
            (preparedDensityPS (N := k + m) χ η R p f₀) Ψ
            (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m)) (noiseVec (k + m) ν)
            (presPathPotential ψ ξ a b (spaceMollify ρ E) (k + m) P₂ Bm ν (testH ψ a x ℓ) t)
            W' d s) w Zk‖ ≤ e₀) ∧
          (∀ Zk, ‖fderiv ℝ (markedMarginal k m (pathWeightedDens P
            (preparedDensityPS (N := k + m) χ η R p f₀) Ψ
            (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m)) (noiseVec (k + m) ν)
            (presPathPotential ψ ξ a b (spaceMollify ρ E) (k + m) P₂ Bm ν (testH ψ a x ℓ) t)
            W' d s) w) Zk‖ ≤ e₁) ∧
          (∀ Zk, ‖fderiv ℝ (fderiv ℝ (markedMarginal k m (pathWeightedDens P
            (preparedDensityPS (N := k + m) χ η R p f₀) Ψ
            (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m)) (noiseVec (k + m) ν)
            (presPathPotential ψ ξ a b (spaceMollify ρ E) (k + m) P₂ Bm ν (testH ψ a x ℓ) t)
            W' d s) w)) Zk‖ ≤ e₂)) ∧
        ((∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ q) * ‖markedMarginal k m (pathWeightedDens P
            (preparedDensityPS (N := k + m) χ η R p f₀) Ψ
            (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m)) (noiseVec (k + m) ν)
            (presPathPotential ψ ξ a b (spaceMollify ρ E) (k + m) P₂ Bm ν (testH ψ a x ℓ) t)
            W' d s) w Zk‖ₑ ≤ ENNReal.ofReal f₀') ∧
          (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ q) * ‖fderiv ℝ (markedMarginal k m
            (pathWeightedDens P (preparedDensityPS (N := k + m) χ η R p f₀) Ψ
            (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m)) (noiseVec (k + m) ν)
            (presPathPotential ψ ξ a b (spaceMollify ρ E) (k + m) P₂ Bm ν (testH ψ a x ℓ) t)
            W' d s) w) Zk‖ₑ ≤ ENNReal.ofReal f₁) ∧
          (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ q) * ‖fderiv ℝ (fderiv ℝ (markedMarginal k m
            (pathWeightedDens P (preparedDensityPS (N := k + m) χ η R p f₀) Ψ
            (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m)) (noiseVec (k + m) ν)
            (presPathPotential ψ ξ a b (spaceMollify ρ E) (k + m) P₂ Bm ν (testH ψ a x ℓ) t)
            W' d s) w)) Zk‖ₑ ≤ ENNReal.ofReal f₂)) := by
  obtain ⟨m1, m2, m3, -, m5, -, m7, -, m9, -⟩ :=
    spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨c₀, c₁, c₂, hV⟩ := pathPotential_presTransition_hyps_testH.{u} hψ hξ ha (k + m) hρ hρc
    hρ0 hρ1 hE hM hB hB0 ht hb hbpos
  obtain ⟨-, hVm, hVC, hV0, hV1, hV2⟩ := hV P₂ Bm hBm ν x ℓ
  obtain ⟨hG, hGs⟩ := preparedDensityPS_C2c (N := k + m) (p := p) hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN
  obtain ⟨e₀, e₁, e₂, g₀, g₁, g₂, h⟩ := cube_smooth_regularity_marked (P := P) k m hW' hψ hξ hζ ha
    hb hbpos m1 m5 m7 m3 m9 m2 ν hG hGs d (T := t) ht hVm hVC hV0 hV1 hV2 Bw q
  exact ⟨e₀, e₁, e₂, g₀, g₁, g₂, fun {s} hs Ψ hΨ hΨm w hw hwB => h hs Ψ hΨ hΨm hw hwB⟩

end TerminalFieldCoulomb.Cube
