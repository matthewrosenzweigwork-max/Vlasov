import Mathlib
import TerminalFieldCoulomb.Cube.CubePsiUnique
import TerminalFieldCoulomb.Cube.CubeLevelNormAll

/-!
# `L^q` integrability of the cube level weights at every split (5c item i7, glue; the corresponding source passage--the corresponding source passage)

`cube_levelWeight_rpow_integrable`: for ONE `N`-particle cube system (smooth data, `0 < ζ < a`, any
inverse-flow family `Ψ`), at every split `j + m' = N` and every `r ∈ [0,T]`,
`Z ↦ ‖P_j(Z) H_j(r, Z)‖^q` is integrable (the `hMk`, `hM1`, `hM2` of `cube_absorbed_data_level`).
It is the `int_u` field of the `ExhaustionData` of `cube_GL_smooth_integrability_all` at level `(j,m')`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`‖P_j H_j(r)‖^q ∈ L¹` at every split** (the corresponding source passage--the corresponding source passage): see the module docstring. -/
theorem cube_levelWeight_rpow_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {N : ℕ}
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) (hζa : ζ < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (hB0 : 0 ≤ B) {ν : ℝ}
    (hν : 0 ≤ ν)
    {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N) (noiseVec N ν) Y₀
      (fun _ => ⊤) Y)
    {χ η : ℝ → ℝ} {L R p : ℝ} {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) (hf₀2 : ContDiff ℝ 2 f₀) (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hL : 0 ≤ L) (hχ : IsAcceptCut χ) (hχ2 : ContDiff ℝ 2 χ)
    (hR : 0 < R) (hN : 1 ≤ N) (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := N) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) {T : ℝ} (hT : 0 < T)
    {Ψ : ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N)
      (noiseVec N ν) (fun r => W r ω) y s) = y)
    {q : ℝ} (hq : 2 ≤ q) (j m' : ℕ) (h' : j + m' = N) {r : ℝ} (hr : r ∈ Icc 0 T) :
    Integrable fun Z : Fin j → Phase1 => ‖retWeight N
      (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
      markedMarginalCast j m' h' (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) r) Z‖ ^ q := by
  subst h'
  obtain ⟨-, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  obtain ⟨χe, -, -, -, hED, -⟩ := cube_GL_smooth_integrability_all j m' hW hψ hξ hζ ha hζa hb hbpos
    hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm x ℓ d
    m0 hT hΨ rfl rfl rfl rfl rfl rfl rfl hq
  have hint := hED.int_u r hr
  refine hint.congr (ae_of_all _ fun Z => ?_)
  have hP : 0 ≤ retWeight (j + m') (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
      markedMarginalCast j m' rfl (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) r) Z :=
    mul_nonneg (Comparison.weightP_pos (N := j + m') hGp0 _).le
      (markedMarginal_nonneg j m' (fun y => pathWeightedDens_nonneg P
        (preparedDensityPS_nonneg hf₀ hχ hp) _ _ _ _ _ _ _ y) (fun z => (Real.exp_pos _).le) Z)
  beta_reduce
  rw [Real.norm_of_nonneg hP, exp_logWeight hGp0]
  simp only [cubeHc, tclamp_eq hr, markedMarginalCast, castPS_rfl]

end TerminalFieldCoulomb.Cube
