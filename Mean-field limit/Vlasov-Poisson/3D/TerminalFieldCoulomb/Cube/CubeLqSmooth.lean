import Mathlib
import TerminalFieldCoulomb.Cube.CubeLqSmoothObl

/-!
# The integrated weighted `L^q` identity at the cube family, smooth data (A75 item 4, partial)

`cube_lq_integrated_identity_lqRHS_smooth`: `cube_lq_integrated_identity_lqRHS` at SMOOTH data
(`f₀, η, χ ∈ C²`, B1) with `hHc`, `hHd`, `hH2`, `hJm`, `hCm`, `hS1`, `hS2`, `hS3` discharged
(`cube_smooth_obligations`).  Remaining labelled obligations: the continuous majorant `Mj`
(`hMc`, `hbd`; A75 item 3, not proved), `ExhaustionData` `hED` and `hI1`–`hI4`.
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
/-- **The integrated weighted `L^q` identity at the cube family, smooth data** (A72 step 6, A75
items 1, 2, 4): see the module docstring. -/
theorem cube_lq_integrated_identity_lqRHS_smooth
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
    (hf₀ : IsAdmissibleDatum f₀) (hf₀2 : ContDiff ℝ 2 f₀) (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hL : 0 ≤ L) (hχ : IsAcceptCut χ) (hχ2 : ContDiff ℝ 2 χ)
    (hR : 0 < R) (hN : 1 ≤ k + m) (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := k + m) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m),
      (∀ s, 0 ≤ s → ∀ ω, MeasurePreserving (Ψ s ω) volume volume ∧
        ∀ y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m))
          (noiseVec (k + m) ν) (fun r => W r ω) y s) = y) ∧
      (∀ s, 0 ≤ s → Measurable fun q : Ω × PS (k + m) => Ψ s q.1 q.2) ∧
    ∀ {H : ℝ → (Fin k → Phase1) → ℝ} {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space}
      {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
      (_hHdef : H = cubeHc k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hJdef : Jc = cubeJc ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hCdef : Cc = cubeCc ψ ξ a b (spaceMollify ρ E) k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hS1def : S1 = cubeS1c ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hS2def : S2 = cubeS2c ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hS3def : S3 = cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) (cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
    {Mj : ℝ → (Fin k → Phase1) → ℝ} (_hMc : Continuous (uncurry Mj))
    (_hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jc r Z i‖ ≤ Mj r Z ∧ ‖Cc r Z i‖ ≤ Mj r Z) ∧ |S1 r Z| ≤ Mj r Z ∧ |S2 r Z| ≤ Mj r Z ∧
        |S3 r Z| ≤ Mj r Z)
    {φ : (Fin k → Phase1) → ℝ} (_hφ : ContDiff ℝ 2 φ) {q : ℝ} (_hq : 2 ≤ q)
    {χe : ℕ → (Fin k → Phase1) → ℝ} (_hχe : ∀ n, ContDiff ℝ 2 (χe n))
    (_hχec : ∀ n, HasCompactSupport (χe n)) (_hχe0 : ∀ n z, 0 ≤ χe n z)
    (_hED : ExhaustionData (volume : Measure (Fin k → Phase1)) T χe
      (fun t z => (Real.exp (φ z) * H t z) ^ q)
      (fun r => lqA' ν φ (H r) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))
      (fun n r => lqBd' ν φ (H r) (χe n) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)))
    (_hI1 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ (q - 2) *
      ∑ i, ‖velSlot (fderiv ℝ (expWt φ (H r)) x) i‖ ^ 2) (volume : Measure (Fin k → Phase1)))
    (_hI2 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ q *
      (fun x => fderiv ℝ φ x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) x) (volume : Measure (Fin k → Phase1)))
    (_hI3 : ∀ r ∈ Icc 0 T, ∀ i, Integrable (fun x =>
      (q - 1) * expWt φ (H r) x ^ (q - 2) * ⟪velSlot (fderiv ℝ (expWt φ (H r)) x) i,
        Real.exp (φ x) • Jc r x i + Real.exp (φ x) • Cc r x i⟫ +
      expWt φ (H r) x ^ (q - 1) * ⟪velSlot (fderiv ℝ φ x) i,
        Real.exp (φ x) • Jc r x i + Real.exp (φ x) • Cc r x i⟫) (volume : Measure (Fin k → Phase1)))
    (_hI4 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ (q - 1) *
      (Real.exp (φ x) * S1 r x + Real.exp (φ x) * S2 r x + Real.exp (φ x) * S3 r x))
      (volume : Measure (Fin k → Phase1)))
    ,    ∀ t ∈ Icc 0 T, ∫ x, (Real.exp (φ x) * H t x) ^ q =
      (∫ x, (Real.exp (φ x) * H 0 x) ^ q) +
        ∫ r in (0 : ℝ)..t, q * lqRHS volume ν q (expWt φ (H r)) (fun i x => velSlot (fderiv ℝ (expWt φ (H r)) x) i) (fun i x => velSlot (fderiv ℝ φ x) i) (fun i x => Real.exp (φ x) • Jc r x i) (fun i x => Real.exp (φ x) • Cc r x i) (fun x => fderiv ℝ φ x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φ Z) * S1 r Z)
          (fun Z => Real.exp (φ Z) * S2 r Z) (fun Z => Real.exp (φ Z) * S3 r Z)  := by
  obtain ⟨Ψ, h1, h2, hall⟩ := cube_lq_integrated_identity_lqRHS k m hW hψ hξ hζ ha hb hbpos hρ hρc
    hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hη hL hχ hR hN hp hlaw P₂ Bm hBm x ℓ d m0 hT
  refine ⟨Ψ, h1, h2, ?_⟩
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def Mj hMc hbd φ hφ q hq χe hχe hχec
    hχe0 hED hI1 hI2 hI3 hI4
  subst hHdef hJdef hCdef hS1def hS2def hS3def
  obtain ⟨⟨hH2', hHc', hHd'⟩, hJm', hCm', hS1', hS2', hS3'⟩ := cube_smooth_obligations k m hW hψ
    hξ hζ ha hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp
    hlaw P₂ Bm hBm x ℓ d m0 hT Ψ h1 h2
  exact hall rfl rfl rfl rfl rfl rfl hHc' hHd' hH2' hJm' hCm' hS1' hS2' hS3' hMc hbd hφ hq hχe hχec
    hχe0 hED hI1 hI2 hI3 hI4

end TerminalFieldCoulomb.Cube
