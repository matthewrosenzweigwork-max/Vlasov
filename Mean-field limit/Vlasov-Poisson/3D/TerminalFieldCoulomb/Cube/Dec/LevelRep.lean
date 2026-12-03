import Mathlib
import TerminalFieldCoulomb.Cube.Dec.Defs
import TerminalFieldCoulomb.Cube.Dec.PsiUnique
import TerminalFieldCoulomb.Cube.CubeLevelRep
import TerminalFieldCoulomb.Cube.CubeLevelWeightInt

/-!
# Decoupled level norms and level representation (A92 refactor, STAGE 7)

`cube_levelNormQ_eq_all_D`, `cube_levelWeight_rpow_integrable_D`, `cube_level_representation_D`:
registered statements for the decoupled density `cubeDensD` and profile `cubeGpD`.
`cubeHc_levelNormQ_eq_all` and `cube_levelNormQ_of_lt` (generic in `(G, w)`) are reused unchanged.
-/


namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u

/-- **ii1 at the concrete cube data**: one `N`-particle cube system (density `cubeDens`, mark
`cubeExpMark d m0 u`), `G_L = Φ_ζ − Φ_a`, `0 < ζ < a`; at every level `k + m = N` and every
`s ∈ [0,T]`, `∫ (e^{φL} H_k(s))^q = levelNormQ N G_L q (F_N(s)) (w(s)) k`. -/
theorem cube_levelNormQ_eq_all_D {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {N : ℕ}
    {ψ φ : Space → ℝ} (hψ : IsRadialMollifier ψ) (ξ : ℝ → ℝ) {ζ a : ℝ} (hζ : 0 < ζ) (hζa : ζ < a)
    (b : ℝ → ℝ) (ρ : Space → ℝ) (E : ℝ → Space → Space) (ν : ℝ) {χ η : ℝ → ℝ} {R p : ℝ}
    {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) (hχ : IsAcceptCut χ) (hp : 0 ≤ p)
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) (Bm : NNReal → Ω₂ → Space)
    (x : Space) (ℓ : Fin 3) (d m0 T : ℝ) (W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ)
    (Ψ : ℝ → Ω → PS N ≃ₜ PS N) {q : ℝ} (k m : ℕ) (hkm : k + m = N) :
    ∀ s ∈ Icc 0 T, ∫ Z, (Real.exp (logWeight N
        (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z) *
        cubeHc k m T (fun r z => cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r
          (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) s Z) ^ q =
      levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) s) k := by
  obtain ⟨-, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  exact cubeHc_levelNormQ_eq_all hGp0
    (fun s _ y => pathWeightedDens_nonneg P (preparedDensityPS_nonneg hf₀ hχ hp) _ _ _ _ _ _ _ y)
    (fun s _ z => (Real.exp_pos _).le) k m hkm

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`‖P_j H_j(r)‖^q ∈ L¹` at every split** (the corresponding source passage--the corresponding source passage): see the module docstring. -/
theorem cube_levelWeight_rpow_integrable_D
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {N : ℕ}
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ φ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) (hζa : ζ < a)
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
      markedMarginalCast j m' h' (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) r) Z‖ ^ q := by
  subst h'
  obtain ⟨-, -, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  obtain ⟨χe, -, -, -, hED, -⟩ := cube_GL_smooth_integrability_all_D j m' hW hψ hφ hξ hζ ha hζa hb hbpos
    hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm x ℓ d
    m0 hT hΨ rfl rfl rfl rfl rfl rfl rfl hq
  have hint := hED.int_u r hr
  refine hint.congr (ae_of_all _ fun Z => ?_)
  have hP : 0 ≤ retWeight (j + m') (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) Z *
      markedMarginalCast j m' rfl (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) r) Z :=
    mul_nonneg (Comparison.weightP_pos (N := j + m') hGp0 _).le
      (markedMarginal_nonneg j m' (fun y => pathWeightedDens_nonneg P
        (preparedDensityPS_nonneg hf₀ hχ hp) _ _ _ _ _ _ _ y) (fun z => (Real.exp_pos _).le) Z)
  beta_reduce
  rw [Real.norm_of_nonneg hP, exp_logWeight hGp0]
  simp only [cubeHc, tclamp_eq hr, markedMarginalCast, castPS_rfl]

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **ii2: per-level integrated representation and continuity** (the corresponding source passage): see the module
docstring. -/
theorem cube_level_representation_D
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
    {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ φ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) (hζa : ζ < a)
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
      (noiseVec N ν) (fun r => W r ω) y s) = y) :
    ∀ {H : ℝ → (Fin k → Phase1) → ℝ} {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space}
      {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
      (_hHdef : H = cubeHc k m T (fun r z => cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hJdef : Jc = cubeJc ψ ζ a k m T (fun r z => cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hCdef : Cc = cubeCc ψ ξ a b (spaceMollify ρ E) k m T (fun r z => cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS1def : S1 = cubeS1c ψ ζ a k m T (fun r z => cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS2def : S2 = cubeS2c ψ ζ a k m T (fun r z => cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS3def : S3 = cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) k m T
        (fun r z => cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) (cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
    {φL : (Fin k → Phase1) → ℝ}
    (_hφLdef : φL = logWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x))
    {q : ℝ} (_hq : 2 ≤ q),
    IntervalIntegrable (fun r => q * lqRHS volume ν q (expWt φL (H r)) (fun i x => velSlot (fderiv ℝ (expWt φL (H r)) x) i) (fun i x => velSlot (fderiv ℝ φL x) i) (fun i x => Real.exp (φL x) • Jc r x i) (fun i x => Real.exp (φL x) • Cc r x i) (fun x => fderiv ℝ φL x (retField ψ ζ a N (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φL x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φL) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φL Z) * S1 r Z)
          (fun Z => Real.exp (φL Z) * S2 r Z) (fun Z => Real.exp (φL Z) * S3 r Z)) volume 0 T ∧
    ContinuousOn (fun t => levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ t) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) t) k) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ t) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) t) k =
      levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ 0) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) 0) k + ∫ r in (0 : ℝ)..t, q * lqRHS volume ν q (expWt φL (H r)) (fun i x => velSlot (fderiv ℝ (expWt φL (H r)) x) i) (fun i x => velSlot (fderiv ℝ φL x) i) (fun i x => Real.exp (φL x) • Jc r x i) (fun i x => Real.exp (φL x) • Cc r x i) (fun x => fderiv ℝ φL x (retField ψ ζ a N (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φL x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φL) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φL Z) * S1 r Z)
          (fun Z => Real.exp (φL Z) * S2 r Z) (fun Z => Real.exp (φL Z) * S3 r Z) := by
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def φL hφLdef q hq
  have hlev := cube_levelNormQ_eq_all_D (φ := φ) P hψ ξ hζ hζa b ρ E ν hf₀ hχ hp P₂ Bm x ℓ d m0 T W Ψ
    (η := η) (R := R) (q := q) k m hkm
  subst hkm
  have hid := cube_lq_integrated_identity_GL_smooth_all_D k m hW hψ hφ hξ hζ ha hζa hb
    hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm
    x ℓ d m0 hT hΨ hHdef hJdef hCdef hS1def hS2def hS3def hφLdef hq
  obtain ⟨χe, -, -, -, hED, hI1, hI2, hI3, hI4⟩ := cube_GL_smooth_integrability_all_D k m hW hψ hφ hξ
    hζ ha hζa hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp
    hlaw P₂ Bm hBm x ℓ d m0 hT hΨ hHdef hJdef hCdef hS1def hS2def hS3def hφLdef hq
  have hH0 : ∀ r ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ H r Z := fun r _ Z => by
    rw [hHdef]
    exact markedMarginal_nonneg k m
      (fun y => pathWeightedDens_nonneg P (preparedDensityPS_nonneg hf₀ hχ hp) _ _ _ _ _ _ _ y)
      (fun z => (Real.exp_pos _).le) Z
  have hNk : ∀ t ∈ Icc (0 : ℝ) T,
      levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ t)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) t) k =
      ∫ x, (Real.exp (φL x) * H t x) ^ q := fun t ht => by
    rw [← hlev t ht, hHdef, hφLdef]
  -- the time integrand agrees with `∫ a′` on `[0,T]`
  have hga : ∀ r ∈ Icc (0 : ℝ) T,
      ∫ x, lqA' ν φL (H r) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q) x =
      q * lqRHS volume ν q (expWt φL (H r)) (fun i x => velSlot (fderiv ℝ (expWt φL (H r)) x) i) (fun i x => velSlot (fderiv ℝ φL x) i) (fun i x => Real.exp (φL x) • Jc r x i) (fun i x => Real.exp (φL x) • Cc r x i) (fun x => fderiv ℝ φL x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φL x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φL) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φL Z) * S1 r Z)
          (fun Z => Real.exp (φL Z) * S2 r Z) (fun Z => Real.exp (φL Z) * S3 r Z) := by
    intro r hr
    have hpt : ∀ x, lqA' ν φL (H r) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
          (fun Z => S1 r Z + S2 r Z + S3 r Z)
          (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
          (fun x => (q - 2) * x ^ q) x =
        q * lqRHSDens ν q (expWt φL (H r)) (fun i x => velSlot (fderiv ℝ (expWt φL (H r)) x) i) (fun i x => velSlot (fderiv ℝ φL x) i) (fun i x => Real.exp (φL x) • Jc r x i) (fun i x => Real.exp (φL x) • Cc r x i) (fun x => fderiv ℝ φL x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φL x) i‖ ^ 2 -
            ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φL) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φL Z) * S1 r Z)
            (fun Z => Real.exp (φL Z) * S2 r Z) (fun Z => Real.exp (φL Z) * S3 r Z) x := fun x =>
      lqA'_eq_q_lqRHSDens hq φL (H r) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z) (fun Z => Real.exp (φL Z) * S1 r Z)
        (fun Z => Real.exp (φL Z) * S2 r Z) (fun Z => Real.exp (φL Z) * S3 r Z) x
        (mul_nonneg (Real.exp_pos _).le (hH0 r hr x)) (by ring)
    simp only [hpt]
    exact integral_q_lqRHSDens (hI1 r hr) (hI2 r hr) (hI3 r hr) (hI4 r hr)
  -- integrability of `r ↦ ∫ a′(r)` on `[0,T]` from `ExhaustionData`
  have := isAddHaar_volume_markCarrier k
  obtain ⟨K, hK⟩ := hED.bound_a
  have hgm := measurable_integral_param (μ := (volume : Measure (Fin k → Phase1))) hED.meas_a
  have hgI : IntegrableOn (fun r => ∫ x, lqA' ν φL (H r) (retField ψ ζ a (k + m)
      (spaceMollify ρ E) r) (Jc r) (Cc r) (fun Z => S1 r Z + S2 r Z + S3 r Z)
      (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
      (fun x => (q - 2) * x ^ q) x) (Icc 0 T) :=
    Measure.integrableOn_of_bounded (M := K) (by simp) hgm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun r hr =>
        (norm_integral_le_integral_norm _).trans (by simpa [Real.norm_eq_abs] using hK r hr)))
  have hgI' := hgI.congr_fun hga measurableSet_Icc
  have hint : IntervalIntegrable _ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 hgI'
  refine ⟨hint, ?_, fun t ht => ?_⟩
  · have hprim := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (a := (0 : ℝ)) (b := T) (by rwa [uIcc_of_le hT.le])
    rw [uIcc_of_le hT.le] at hprim
    have hc := (continuousOn_const (c := ∫ x, (Real.exp (φL x) * H 0 x) ^ q)
      (s := Icc (0 : ℝ) T)).add hprim
    refine hc.congr fun t ht => ?_
    rw [hNk t ht, hid t ht]
    rfl
  · rw [hNk t ht, hid t ht, hNk 0 ⟨le_rfl, hT.le⟩]

end TerminalFieldCoulomb.Cube
