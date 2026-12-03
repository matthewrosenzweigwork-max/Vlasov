import Mathlib
import TerminalFieldCoulomb.Cube.CubeGLSmoothIntegrability

/-!
# Uniqueness of the inverse flow `Ψ` and `∀ Ψ` forms of the cube `L^q` identity (5c item ii0)

A84 caveat: `cube_lq_integrated_identity_GL_smooth` and its companion
`cube_GL_smooth_integrability` each produce their inverse-flow family `Ψ` existentially.

* `cube_Psi_unique`: two families inverting the time-`s` flow maps of the cube drift agree at every
  `s ≥ 0` (pointwise in the noise `ω`).
* `cubeDens_eq_of_inverse_flow`: hence the cube density `F_N(s)` (the corresponding source passage) does not depend on the
  choice of `Ψ` for `s ≥ 0`.
* `cubeHc_congr` … `cubeS3c_congr`: the clamped data read the density only at `tclamp T s ≥ 0`.
* `cube_lq_integrated_identity_GL_smooth_all`, `cube_GL_smooth_integrability_all`: the identity and
  its integrability companion for EVERY inverse-flow family `Ψ` (so for one common `Ψ`).
-/


namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

/-- **Inverse-flow uniqueness** (ii0): two families `Ψ₁ Ψ₂` inverting the time-`s` flow map of the
cube drift (for `s ≥ 0`) agree at every `s ≥ 0` and every noise path. -/
theorem cube_Psi_unique {Ω : Type*} {N : ℕ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space} {ν : ℝ}
    {Ψ₁ Ψ₂ : ℝ → Ω → PS N ≃ₜ PS N}
    (h₁ : ∀ s, 0 ≤ s → ∀ ω y, Ψ₁ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) (fun r => W r ω) y s) = y)
    (h₂ : ∀ s, 0 ≤ s → ∀ ω y, Ψ₂ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) (fun r => W r ω) y s) = y) :
    ∀ s, 0 ≤ s → Ψ₁ s = Ψ₂ s := by
  intro s hs
  funext ω
  have hΦ : ∀ y, HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) (fun r => W r ω) y s =
      (Ψ₁ s ω).symm y := fun y => by
    rw [← h₁ s hs ω y, Homeomorph.symm_apply_apply, h₁ s hs ω y]
  refine Homeomorph.ext fun z => ?_
  have := h₂ s hs ω (Ψ₁ s ω z)
  rw [hΦ, Homeomorph.symm_apply_apply] at this
  rw [this]

/-- The cube density `F_N(s)` (`cubeDens`) is the same for any two inverse-flow families, `s ≥ 0`. -/
theorem cubeDens_eq_of_inverse_flow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : ℕ}
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ a : ℝ} {b : ℝ → ℝ} {ρ : Space → ℝ} {E : ℝ → Space → Space}
    {ν : ℝ} {χ η : ℝ → ℝ} {R p : ℝ} {f₀ : Phase → ℝ} {Ω₂ : Type u} [MeasurableSpace Ω₂]
    {P₂ : Measure Ω₂} {Bm : NNReal → Ω₂ → Space} {x : Space} {ℓ : Fin 3} {d T : ℝ}
    {Ψ₁ Ψ₂ : ℝ → Ω → PS N ≃ₜ PS N}
    (h₁ : ∀ s, 0 ≤ s → ∀ ω y, Ψ₁ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N)
      (noiseVec N ν) (fun r => W r ω) y s) = y)
    (h₂ : ∀ s, 0 ≤ s → ∀ ω y, Ψ₂ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) N)
      (noiseVec N ν) (fun r => W r ω) y s) = y) :
    ∀ s, 0 ≤ s → cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ₁ s =
      cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ₂ s := fun s hs => by
  simp only [cubeDens, cube_Psi_unique h₁ h₂ s hs]

section Congr

variable {k m : ℕ} {T : ℝ} {G₁ G₂ : ℝ → PS (k + m) → ℝ} {w : ℝ → Phase1 → ℝ}

theorem tclamp_nonneg' (T s : ℝ) : 0 ≤ tclamp T s := le_max_left _ _

theorem cubeHc_congr (hG : ∀ s, 0 ≤ s → G₁ s = G₂ s) : cubeHc k m T G₁ w = cubeHc k m T G₂ w := by
  funext s Z; simp only [cubeHc, hG _ (tclamp_nonneg' T s)]

theorem cubeJc_congr {ψ : Space → ℝ} {ζ a : ℝ} (hG : ∀ s, 0 ≤ s → G₁ s = G₂ s) :
    cubeJc ψ ζ a k m T G₁ w = cubeJc ψ ζ a k m T G₂ w := by
  funext s Z; simp only [cubeJc, hG _ (tclamp_nonneg' T s)]

theorem cubeCc_congr {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
    (hG : ∀ s, 0 ≤ s → G₁ s = G₂ s) :
    cubeCc ψ ξ a b E k m T G₁ w = cubeCc ψ ξ a b E k m T G₂ w := by
  funext s Z i; simp only [cubeCc, hG _ (tclamp_nonneg' T s)]

theorem cubeS1c_congr {ψ : Space → ℝ} {ζ a : ℝ} (hG : ∀ s, 0 ≤ s → G₁ s = G₂ s) :
    cubeS1c ψ ζ a k m T G₁ w = cubeS1c ψ ζ a k m T G₂ w := by
  funext s Z; simp only [cubeS1c, hG _ (tclamp_nonneg' T s)]

theorem cubeS2c_congr {ψ : Space → ℝ} {ζ a : ℝ} (hG : ∀ s, 0 ≤ s → G₁ s = G₂ s) :
    cubeS2c ψ ζ a k m T G₁ w = cubeS2c ψ ζ a k m T G₂ w := by
  funext s Z; simp only [cubeS2c, hG _ (tclamp_nonneg' T s)]

theorem cubeS3c_congr {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
    {d : ℝ} {g S : ℝ → Phase1 → ℝ} (hG : ∀ s, 0 ≤ s → G₁ s = G₂ s) :
    cubeS3c ψ ξ a b E d g k m T G₁ w S = cubeS3c ψ ξ a b E d g k m T G₂ w S := by
  funext s Z; simp only [cubeS3c, hG _ (tclamp_nonneg' T s)]

end Congr

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`∀ Ψ` form of `cube_lq_integrated_identity_GL_smooth`** (A84 caveat): the integrated weighted
`L^q` identity holds for EVERY family `Ψ` inverting the time-`s` flow maps (`s ≥ 0`), not only for
the one produced by the existential; by `cube_Psi_unique` all such families agree for `s ≥ 0`, and
all data of the identity read `Ψ` only at clamped times `tclamp T s ≥ 0`. -/
theorem cube_lq_integrated_identity_GL_smooth_all
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] (k m : ℕ)
    {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) (hζa : ζ < a)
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
      (_hHdef : H = cubeHc k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hJdef : Jc = cubeJc ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hCdef : Cc = cubeCc ψ ξ a b (spaceMollify ρ E) k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hS1def : S1 = cubeS1c ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hS2def : S2 = cubeS2c ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hS3def : S3 = cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) (cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
    {φ : (Fin k → Phase1) → ℝ}
    (_hφdef : φ = logWeight (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x))
    {q : ℝ} (_hq : 2 ≤ q),
    ∀ t ∈ Icc 0 T, ∫ x, (Real.exp (φ x) * H t x) ^ q =
      (∫ x, (Real.exp (φ x) * H 0 x) ^ q) +
        ∫ r in (0 : ℝ)..t, q * lqRHS volume ν q (expWt φ (H r)) (fun i x => velSlot (fderiv ℝ (expWt φ (H r)) x) i) (fun i x => velSlot (fderiv ℝ φ x) i) (fun i x => Real.exp (φ x) • Jc r x i) (fun i x => Real.exp (φ x) • Cc r x i) (fun x => fderiv ℝ φ x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φ Z) * S1 r Z)
          (fun Z => Real.exp (φ Z) * S2 r Z) (fun Z => Real.exp (φ Z) * S3 r Z)  := by
  obtain ⟨Ψ₀, h1, -, hall⟩ := cube_lq_integrated_identity_GL_smooth k m hW hψ hξ hζ ha hζa hb
    hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm
    x ℓ d m0 hT
  have hG := cubeDens_eq_of_inverse_flow (P := P) (χ := χ) (η := η) (R := R) (p := p) (f₀ := f₀)
    (P₂ := P₂) (Bm := Bm) (x := x) (ℓ := ℓ) (d := d) (T := T) hΨ (fun s hs ω y => (h1 s hs ω).2 y)
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def φ hφdef q hq
  exact hall (hHdef.trans (cubeHc_congr hG)) (hJdef.trans (cubeJc_congr hG))
    (hCdef.trans (cubeCc_congr hG)) (hS1def.trans (cubeS1c_congr hG))
    (hS2def.trans (cubeS2c_congr hG)) (hS3def.trans (cubeS3c_congr hG)) hφdef hq

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`∀ Ψ` form of `cube_GL_smooth_integrability`** (A84 caveat): same data, every inverse-flow
family `Ψ`. -/
theorem cube_GL_smooth_integrability_all
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] (k m : ℕ)
    {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) (hζa : ζ < a)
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
      (_hHdef : H = cubeHc k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hJdef : Jc = cubeJc ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hCdef : Cc = cubeCc ψ ξ a b (spaceMollify ρ E) k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hS1def : S1 = cubeS1c ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hS2def : S2 = cubeS2c ψ ζ a k m T (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hS3def : S3 = cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) k m T
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) (cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
    {φ : (Fin k → Phase1) → ℝ}
    (_hφdef : φ = logWeight (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x))
    {q : ℝ} (_hq : 2 ≤ q),
    ∃ χe : ℕ → (Fin k → Phase1) → ℝ, (∀ n, ContDiff ℝ 2 (χe n)) ∧ (∀ n, HasCompactSupport (χe n)) ∧
      (∀ n z, 0 ≤ χe n z) ∧
      ExhaustionData (volume : Measure (Fin k → Phase1)) T χe
      (fun t z => (Real.exp (φ z) * H t z) ^ q)
      (fun r => lqA' ν φ (H r) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))
      (fun n r => lqBd' ν φ (H r) (χe n) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)) ∧
    (∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ (q - 2) *
      ∑ i, ‖velSlot (fderiv ℝ (expWt φ (H r)) x) i‖ ^ 2) (volume : Measure (Fin k → Phase1))) ∧
    (∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ q *
      (fun x => fderiv ℝ φ x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) x) (volume : Measure (Fin k → Phase1))) ∧
    (∀ r ∈ Icc 0 T, ∀ i, Integrable (fun x =>
      (q - 1) * expWt φ (H r) x ^ (q - 2) * ⟪velSlot (fderiv ℝ (expWt φ (H r)) x) i,
        Real.exp (φ x) • Jc r x i + Real.exp (φ x) • Cc r x i⟫ +
      expWt φ (H r) x ^ (q - 1) * ⟪velSlot (fderiv ℝ φ x) i,
        Real.exp (φ x) • Jc r x i + Real.exp (φ x) • Cc r x i⟫) (volume : Measure (Fin k → Phase1))) ∧
    (∀ r ∈ Icc 0 T, Integrable (fun x => expWt φ (H r) x ^ (q - 1) *
      (Real.exp (φ x) * S1 r x + Real.exp (φ x) * S2 r x + Real.exp (φ x) * S3 r x))
      (volume : Measure (Fin k → Phase1))) := by
  obtain ⟨Ψ₀, h1, -, hall⟩ := cube_GL_smooth_integrability k m hW hψ hξ hζ ha hζa hb
    hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm
    x ℓ d m0 hT
  have hG := cubeDens_eq_of_inverse_flow (P := P) (χ := χ) (η := η) (R := R) (p := p) (f₀ := f₀)
    (P₂ := P₂) (Bm := Bm) (x := x) (ℓ := ℓ) (d := d) (T := T) hΨ (fun s hs ω y => (h1 s hs ω).2 y)
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def φ hφdef q hq
  exact hall (hHdef.trans (cubeHc_congr hG)) (hJdef.trans (cubeJc_congr hG))
    (hCdef.trans (cubeCc_congr hG)) (hS1def.trans (cubeS1c_congr hG))
    (hS2def.trans (cubeS2c_congr hG)) (hS3def.trans (cubeS3c_congr hG)) hφdef hq

end TerminalFieldCoulomb.Cube
