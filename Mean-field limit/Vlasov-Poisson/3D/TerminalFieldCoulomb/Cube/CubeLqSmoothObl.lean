import Mathlib
import TerminalFieldCoulomb.Cube.CubeLqObligations
import TerminalFieldCoulomb.Cube.CubeConcreteAll

/-!
# Concrete smooth-data obligations of the cube `L^q` identity (A75 items 1 and 2)

`cube_smooth_obligations`: at SMOOTH data (`f₀, η, χ ∈ C²`, B1) and any family `Ψ` of inverse
path maps with the properties exported by `cube_hweak_concrete`, the clamped cube families satisfy
`hHc`, `hHd`, `hH2`, `hJm`, `hCm`, `hS1`, `hS2`, `hS3`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Regularity and joint-measurability obligations of the cube `L^q` identity at smooth data**
(A75 items 1 and 2): `hHc`, `hHd`, `hH2`, `hJm`, `hCm`, `hS1`, `hS2`, `hS3` for the clamped
families `cubeHc, cubeJc, cubeCc, cubeS1c, cubeS2c, cubeS3c`. -/
theorem cube_smooth_obligations
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] (k m : ℕ)
    {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (hB0 : 0 ≤ B) {ν : ℝ}
    (hν : 0 ≤ ν)
    {Y₀ : Ω → PS (k + m)} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS (k + m)}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m)) (noiseVec (k + m) ν) Y₀
      (fun _ => ⊤) Y)
    {χ η : ℝ → ℝ} {L R p : ℝ} {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) (hf₀2 : ContDiff ℝ 2 f₀)
    (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hL : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hχ2 : ContDiff ℝ 2 χ)
    (hR : 0 < R) (hN : 1 ≤ k + m) (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := k + m) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) {T : ℝ} (hT : 0 < T)
    (Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m))
    (hΨ : ∀ s, 0 ≤ s → ∀ ω, MeasurePreserving (Ψ s ω) volume volume ∧
      ∀ y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m))
        (noiseVec (k + m) ν) (fun r => W r ω) y s) = y)
    (hΨm : ∀ s, 0 ≤ s → Measurable fun q : Ω × PS (k + m) => Ψ s q.1 q.2) :
    ((∀ s, ContDiff ℝ 2 (cubeHc k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) s)) ∧
    Continuous (uncurry (cubeHc k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))) ∧
    Continuous (fun q : ℝ × (Fin k → Phase1) => fderiv ℝ (cubeHc k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) q.1) q.2)) ∧
    (∀ i, Measurable fun q : ℝ × (Fin k → Phase1) => cubeJc ψ ζ a k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) q.1 q.2 i) ∧
    (∀ i, Measurable fun q : ℝ × (Fin k → Phase1) => cubeCc ψ ξ a b (spaceMollify ρ E) k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) q.1 q.2 i) ∧
    (Measurable fun q : ℝ × (Fin k → Phase1) => cubeS1c ψ ζ a k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) q.1 q.2) ∧
    (Measurable fun q : ℝ × (Fin k → Phase1) => cubeS2c ψ ζ a k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) q.1 q.2) ∧
    (Measurable fun q : ℝ × (Fin k → Phase1) =>
      cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T))
        (cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) q.1 q.2) := by
  obtain ⟨m1, m2, -, -, -, -, -, -, -, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨c₀, c₁, c₂, hV⟩ := pathPotential_presTransition_hyps_testH.{u} hψ hξ ha (k + m) hρ hρc
    hρ0 hρ1 hE hM hB hB0 hT.le hb hbpos
  obtain ⟨-, hVm, -, hV0, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField (k + m)
  have hG₀m : Measurable (preparedDensityPS (N := k + m) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  obtain ⟨M₀, hM₀⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p) hf₀ hη
    hL hχ hR hN).1
  obtain ⟨R', hR'0, hR'⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p)
    hf₀ hη hL hχ hR hN).2
  obtain ⟨hgC, hgbw, Bg, hgB, hDgB⟩ := cube_presTransition_mark hψ hρ hρc hρ0 hρ1 hE hM hB hB0 ha x
    ℓ hT P₂ Bm hBm hν
  obtain ⟨Bw, BS, hB1, hB2, hSB, hSc⟩ := cubeExpMark_bounds hT hν hgC hgB hDgB d m0
  have hwg := isC12On_cubeExpMark (d := d) (m := m0) hT hgC
  have hWc : ∀ ω, Continuous fun t => W t ω := fun ω => hW.cont ω
  have hWm : ∀ t, Measurable fun ω => W t ω := fun t => (hW.adapted t).mono (ℱ.le _) le_rfl
  have hGcm := measurable_pathWeightedDens_clamped (P := P) hbL hWc hWm hVm hT.le hG₀m d Ψ
    (fun s hs ω y => (hΨ s hs ω).2 y)
  have hYm : ∀ s, 0 ≤ s → Measurable (Y s) := fun s _ => (hY.adapted s).mono (ℱ.le s) le_rfl
  have hYc : ∀ ω, ContinuousOn (fun s => Y s ω) (Icc 0 T) := fun ω =>
    hY.cont ω T hT.le (WithTop.coe_lt_top T)
  obtain ⟨e₀, e₁, e₂, f₀', f₁, f₂, hreg⟩ := cube_smooth_regularity_concrete_all k m hW hψ hξ hζ ha
    hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 ν hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN P₂ Bm hBm x ℓ d hT.le
    Bw 0
  have hslice : ∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginal k m
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) s)) ∧
      (∀ Zk, ‖fderiv ℝ (markedMarginal k m
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) s)) Zk‖ ≤ e₁) ∧
      (∀ Zk, ‖fderiv ℝ (fderiv ℝ (markedMarginal k m
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) s))) Zk‖ ≤ e₂) := fun s hs => by
    obtain ⟨h1, -, h3, h4⟩ := (hreg hs (Ψ s) (fun ω y => (hΨ s hs.1 ω).2 y) (hΨm s hs.1)
      (w := cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) s)
      (isC12On_continuous_slice hwg hs).measurable (fun z => hB1 s hs z)).1
    exact ⟨h1, h3, h4⟩
  exact cube_obligations_of (P := P) (Y := Y) hψ hξ hζ ha hb hbpos m1.continuous hT hgC hGcm hYm
    hYc hVm hV0
    (fun s hs => pathWeightedDens_integrable hW hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField m2 ν
      hG₀m hM₀ hR'0 hR' d hT.le hVm hV0 hs (Ψ s) (fun ω y => (hΨ s hs.1 ω).2 y) (hΨm s hs.1))
    (fun s hs h hh ⟨c, hc⟩ => expect_path_weight_eq_integral_pathWeightedDens hW hbL (hY₀ 0) hY
      hG₀m (preparedDensityPS_nonneg hf₀ hχ hp) hlaw hs.1 (Ψ s)
      (fun ω y => (hΨ s hs.1 ω).2 y) (fun ω => (hΨ s hs.1 ω).1) (hΨm s hs.1) hVm (c₀ := c₀)
      (fun σ hσ => hV0 σ ⟨hσ.1, hσ.2.trans hs.2⟩) hh hc d)
    hB1 (fun s hs => (hslice s hs).1) (fun s hs => (hslice s hs).2.1)
    (fun s hs => (hslice s hs).2.2)

end TerminalFieldCoulomb.Cube
