import Mathlib
import TerminalFieldCoulomb.Cube.Dec.Defs
import TerminalFieldCoulomb.Cube.Dec.LqChain
import TerminalFieldCoulomb.Cube.CubePsiUnique

/-!
# Decoupled `∀ Ψ` forms of the smooth `L^q` identity (A92 refactor, STAGE 7)

`cubeDensD_eq_of_inverse_flow`, `cube_lq_integrated_identity_GL_smooth_all_D`,
`cube_GL_smooth_integrability_all_D`: the registered statements for the decoupled density/profile.
`cube_Psi_unique` (drift only) and the `cubeHc_congr`, ... lemmas (generic in `(G, w)`) are reused
unchanged.  A registered local test function named `φ` is renamed `φL`.
-/


namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u

/-- The decoupled cube density `F_N(s)` (`cubeDensD`) is the same for any two inverse-flow families, `s ≥ 0`. -/
theorem cubeDensD_eq_of_inverse_flow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : ℕ}
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    {ψ φ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {ρ : Space → ℝ} {E : ℝ → Space → Space}
    {ν : ℝ} {χ η : ℝ → ℝ} {R p : ℝ} {f₀ : Phase → ℝ} {Ω₂ : Type u} [MeasurableSpace Ω₂]
    {P₂ : Measure Ω₂} {Bm : NNReal → Ω₂ → Space} {x : Space} {ℓ : Fin 3} {d T : ℝ}
    {Ψ₁ Ψ₂ : ℝ → Ω → PS N ≃ₜ PS N}
    (h₁ : ∀ s, 0 ≤ s → ∀ ω y, Ψ₁ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N)
      (noiseVec N ν) (fun r => W r ω) y s) = y)
    (h₂ : ∀ s, 0 ≤ s → ∀ ω y, Ψ₂ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N)
      (noiseVec N ν) (fun r => W r ω) y s) = y) :
    ∀ s, 0 ≤ s → cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ₁ s =
      cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ₂ s := fun s hs => by
  simp only [cubeDensD, cube_Psi_unique h₁ h₂ s hs]

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`∀ Ψ` form of `cube_lq_integrated_identity_GL_smooth`** (A84 caveat): the integrated weighted
`L^q` identity holds for EVERY family `Ψ` inverting the time-`s` flow maps (`s ≥ 0`), not only for
the one produced by the existential; by `cube_Psi_unique` all such families agree for `s ≥ 0`, and
all data of the identity read `Ψ` only at clamped times `tclamp T s ≥ 0`. -/
theorem cube_lq_integrated_identity_GL_smooth_all_D
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] (k m : ℕ)
    {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ φ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) (hζa : ζ < a)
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
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) {T : ℝ} (hT : 0 < T)
    {Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m)}
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m))
      (noiseVec (k + m) ν) (fun r => W r ω) y s) = y) :
    ∀ {H : ℝ → (Fin k → Phase1) → ℝ} {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space}
      {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
      (_hHdef : H = cubeHc k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hJdef : Jc = cubeJc ψ ζ a k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hCdef : Cc = cubeCc ψ ξ a b (spaceMollify ρ E) k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS1def : S1 = cubeS1c ψ ζ a k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS2def : S2 = cubeS2c ψ ζ a k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS3def : S3 = cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) (cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
    {φL : (Fin k → Phase1) → ℝ}
    (_hφLdef : φL = logWeight (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x))
    {q : ℝ} (_hq : 2 ≤ q),
    ∀ t ∈ Icc 0 T, ∫ x, (Real.exp (φL x) * H t x) ^ q =
      (∫ x, (Real.exp (φL x) * H 0 x) ^ q) +
        ∫ r in (0 : ℝ)..t, q * lqRHS volume ν q (expWt φL (H r)) (fun i x => velSlot (fderiv ℝ (expWt φL (H r)) x) i) (fun i x => velSlot (fderiv ℝ φL x) i) (fun i x => Real.exp (φL x) • Jc r x i) (fun i x => Real.exp (φL x) • Cc r x i) (fun x => fderiv ℝ φL x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φL x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φL) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φL Z) * S1 r Z)
          (fun Z => Real.exp (φL Z) * S2 r Z) (fun Z => Real.exp (φL Z) * S3 r Z)  := by
  obtain ⟨Ψ₀, h1, -, hall⟩ := cube_lq_integrated_identity_GL_smooth_D k m hW hψ hφ hξ hζ ha hζa hb
    hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm
    x ℓ d m0 hT
  have hG := cubeDensD_eq_of_inverse_flow (P := P) (φ := φ) (χ := χ) (η := η) (R := R) (p := p) (f₀ := f₀)
    (P₂ := P₂) (Bm := Bm) (x := x) (ℓ := ℓ) (d := d) (T := T) hΨ (fun s hs ω y => (h1 s hs ω).2 y)
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def φL hφLdef q hq
  exact hall (hHdef.trans (cubeHc_congr hG)) (hJdef.trans (cubeJc_congr hG))
    (hCdef.trans (cubeCc_congr hG)) (hS1def.trans (cubeS1c_congr hG))
    (hS2def.trans (cubeS2c_congr hG)) (hS3def.trans (cubeS3c_congr hG)) hφLdef hq

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`∀ Ψ` form of `cube_GL_smooth_integrability`** (A84 caveat): same data, every inverse-flow
family `Ψ`. -/
theorem cube_GL_smooth_integrability_all_D
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] (k m : ℕ)
    {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ φ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) (hζa : ζ < a)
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
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) {T : ℝ} (hT : 0 < T)
    {Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m)}
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m))
      (noiseVec (k + m) ν) (fun r => W r ω) y s) = y) :
    ∀ {H : ℝ → (Fin k → Phase1) → ℝ} {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space}
      {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
      (_hHdef : H = cubeHc k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hJdef : Jc = cubeJc ψ ζ a k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hCdef : Cc = cubeCc ψ ξ a b (spaceMollify ρ E) k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS1def : S1 = cubeS1c ψ ζ a k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS2def : S2 = cubeS2c ψ ζ a k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS3def : S3 = cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) (cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
    {φL : (Fin k → Phase1) → ℝ}
    (_hφLdef : φL = logWeight (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x))
    {q : ℝ} (_hq : 2 ≤ q),
    ∃ χe : ℕ → (Fin k → Phase1) → ℝ, (∀ n, ContDiff ℝ 2 (χe n)) ∧ (∀ n, HasCompactSupport (χe n)) ∧
      (∀ n z, 0 ≤ χe n z) ∧
      ExhaustionData (volume : Measure (Fin k → Phase1)) T χe
      (fun t z => (Real.exp (φL z) * H t z) ^ q)
      (fun r => lqA' ν φL (H r) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))
      (fun n r => lqBd' ν φL (H r) (χe n) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)) ∧
    (∀ r ∈ Icc 0 T, Integrable (fun x => expWt φL (H r) x ^ (q - 2) *
      ∑ i, ‖velSlot (fderiv ℝ (expWt φL (H r)) x) i‖ ^ 2) (volume : Measure (Fin k → Phase1))) ∧
    (∀ r ∈ Icc 0 T, Integrable (fun x => expWt φL (H r) x ^ q *
      (fun x => fderiv ℝ φL x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φL x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φL) x (velBasis i c) (velBasis i c)) x) (volume : Measure (Fin k → Phase1))) ∧
    (∀ r ∈ Icc 0 T, ∀ i, Integrable (fun x =>
      (q - 1) * expWt φL (H r) x ^ (q - 2) * ⟪velSlot (fderiv ℝ (expWt φL (H r)) x) i,
        Real.exp (φL x) • Jc r x i + Real.exp (φL x) • Cc r x i⟫ +
      expWt φL (H r) x ^ (q - 1) * ⟪velSlot (fderiv ℝ φL x) i,
        Real.exp (φL x) • Jc r x i + Real.exp (φL x) • Cc r x i⟫) (volume : Measure (Fin k → Phase1))) ∧
    (∀ r ∈ Icc 0 T, Integrable (fun x => expWt φL (H r) x ^ (q - 1) *
      (Real.exp (φL x) * S1 r x + Real.exp (φL x) * S2 r x + Real.exp (φL x) * S3 r x))
      (volume : Measure (Fin k → Phase1))) := by
  obtain ⟨Ψ₀, h1, -, hall⟩ := cube_GL_smooth_integrability_D k m hW hψ hφ hξ hζ ha hζa hb
    hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm
    x ℓ d m0 hT
  have hG := cubeDensD_eq_of_inverse_flow (P := P) (φ := φ) (χ := χ) (η := η) (R := R) (p := p) (f₀ := f₀)
    (P₂ := P₂) (Bm := Bm) (x := x) (ℓ := ℓ) (d := d) (T := T) hΨ (fun s hs ω y => (h1 s hs ω).2 y)
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def φL hφLdef q hq
  exact hall (hHdef.trans (cubeHc_congr hG)) (hJdef.trans (cubeJc_congr hG))
    (hCdef.trans (cubeCc_congr hG)) (hS1def.trans (cubeS1c_congr hG))
    (hS2def.trans (cubeS2c_congr hG)) (hS3def.trans (cubeS3c_congr hG)) hφLdef hq

end TerminalFieldCoulomb.Cube
