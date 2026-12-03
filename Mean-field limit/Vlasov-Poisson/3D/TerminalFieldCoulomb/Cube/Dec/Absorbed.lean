import Mathlib
import TerminalFieldCoulomb.Cube.Dec.Defs
import TerminalFieldCoulomb.Cube.Dec.MarkUnif
import TerminalFieldCoulomb.Cube.Dec.PsiUnique
import TerminalFieldCoulomb.Cube.Dec.LevelRep
import TerminalFieldCoulomb.Cube.Dec.Initial
import TerminalFieldCoulomb.Cube.CubeAbsorbedFamily

/-!
# Decoupled absorbed data (A92 refactor, STAGE 9; A90(B))

`cube_dens_regular_D`, `cube_absorbed_data_time_D`, `cube_absorbed_data_D`: the registered
statements for the decoupled density `cubeDensD` and profile `cubeGpD` (test mollifier `φ`
independent of the drift/clip mollifier `ψ`).  `cube_absorbed_data_D` is f₀-uniform: the constants
`C, C_δ` are chosen before `N` AND before `f₀` and depend only on `t, r, Mf, ψ, φ, M, B`
(`r` support radius, `Mf` sup bound of `f₀`); the eventual-in-`N` threshold is also independent of
`f₀` (the smallness constant is `Ch`, a function of `φ` alone).  `cube_absorbed_scalars_eventually`
and `cube_absorbed_data_level` (abstract) are reused unchanged.
-/


namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u v

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Measurable, integrable, nonnegative cube density at `s ∈ [0,T]`**: see the module docstring. -/
theorem cube_dens_regular_D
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
    (hR : 0 < R) (hN : 1 ≤ (k + m)) (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := k + m) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) {T : ℝ} (hT : 0 < T)
    {Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m)}
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m))
      (noiseVec (k + m) ν) (fun r => W r ω) y s) = y)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    Measurable (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s) ∧
    Integrable (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s) ∧
    ∀ y, 0 ≤ cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s y := by
  obtain ⟨Ψ₀, h1, h2, -⟩ := cube_GL_smooth_integrability_D k m hW hψ hφ hξ hζ ha hζa hb hbpos hρ hρc hρ0
    hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm x ℓ d m0 hT
  have hG := cubeDensD_eq_of_inverse_flow (P := P) (φ := φ) (χ := χ) (η := η) (R := R) (p := p) (f₀ := f₀)
    (P₂ := P₂) (Bm := Bm) (x := x) (ℓ := ℓ) (d := d) (T := T) hΨ
    (fun s hs ω y => (h1 s hs ω).2 y) s hs.1
  rw [hG]
  obtain ⟨m1, m2, -, -, -, -, -, -, -, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨c₀, c₁, c₂, hV⟩ := pathPotential_presTransition_hyps_testHD.{u} hψ hφ hξ ha (k + m) hρ hρc
    hρ0 hρ1 hE hM hB hB0 hT.le hb hbpos
  obtain ⟨-, hVm, -, hV0, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField (k + m)
  have hG₀m : Measurable (preparedDensityPS (N := k + m) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  obtain ⟨M₀, hM₀⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p) hf₀ hη
    hL hχ hR hN).1
  obtain ⟨R', hR'0, hR'⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p)
    hf₀ hη hL hχ hR hN).2
  have hWc : ∀ ω, Continuous fun t => W t ω := fun ω => hW.cont ω
  have hWm : ∀ t, Measurable fun ω => W t ω := fun t => (hW.adapted t).mono (ℱ.le _) le_rfl
  have hGcm := measurable_pathWeightedDens_clamped (P := P) hbL hWc hWm hVm hT.le hG₀m d Ψ₀
    (fun s hs ω y => (h1 s hs ω).2 y)
  refine ⟨?_, pathWeightedDens_integrable hW hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField m2 ν
      hG₀m hM₀ hR'0 hR' d hT.le hVm hV0 hs (Ψ₀ s) (fun ω y => (h1 s hs.1 ω).2 y) (h2 s hs.1),
    fun y => pathWeightedDens_nonneg P (preparedDensityPS_nonneg hf₀ hχ hp) _ _ _ _ _ _ _ y⟩
  have := hGcm.comp ((measurable_const (a := s)).prodMk (measurable_id (α := PS (k + m))))
  convert this using 1
  funext y
  simp only [Function.comp, id, cubeDensD, tclamp_eq hs]

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`CubeAbsorbedData` at one time and level for the concrete cube system** (the corresponding source passage--the corresponding source passage): see the
module docstring. -/
theorem cube_absorbed_data_time_D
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
    (hR : 0 < R) (hN : 1 ≤ (k + m)) (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := k + m) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) {T : ℝ} (hT : 0 < T)
    {Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m)}
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m))
      (noiseVec (k + m) ν) (fun r => W r ω) y s) = y)
    {u : ℝ} (hu : u ∈ Icc 0 T) {pp q : ℝ} (hpq : pp.HolderConjugate q) (hq : 4 ≤ q)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hg : HRS.IsC12On T univ (cubeGpD P₂ Bm ν ρ E φ a x ℓ T))
    {Cw A1 D Gv DS C ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hw : ∀ z, |cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u z| ≤ Cw)
    (hDw : ∀ z, velDerivNorm (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u) z ≤ A1)
    (hD : ∫⁻ z : Phase, ‖velGradVec (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u)
      (WithLp.ofLp z)‖ₑ ^ pp * ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ pp)
    (hD0 : 0 ≤ D) (hGv0 : 0 ≤ Gv)
    (hGv : ∀ (z : Phase1) (c : Space),
      |fderiv ℝ (cubeGpD P₂ Bm ν ρ E φ a x ℓ T u) z ((0 : Space), c)| ≤ Gv * ‖c‖)
    (hSm : Measurable (cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u))
    (hS0 : ∀ z, 0 ≤ cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u z)
    (hDS : ∫⁻ z : Phase, ‖cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u (WithLp.ofLp z)‖ₑ ^ pp *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal DS ^ pp) (hDS0 : 0 ≤ DS)
    (hqb : q * b u ^ 2 ≤ ν)
    (hMpos : 0 < levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u) k ^ (1 / q))
    (hCC : (8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Cw) ^ 2 ≤ C)
    (hs1 : Comparison.fluxConst * Comparison.kappa a q * A1 ≤ C * ε₁)
    (hs3 : 2 * |d| * b u * Gv ≤ C * ε₂)
    (hs2 : Comparison.fluxConst * Cw * Comparison.kappa a q * D ≤ δ₁) (hs4 : DS ≤ δ₂) :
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
      (_hφLdef : φL = logWeight (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x)),
      CubeAbsorbedData k (k + m) q ν (Comparison.kappa a q) C ε₁ ε₂ δ₁ δ₂
        (q * lqRHS volume ν q (expWt φL (H u)) (fun i x => velSlot (fderiv ℝ (expWt φL (H u)) x) i) (fun i x => velSlot (fderiv ℝ φL x) i) (fun i x => Real.exp (φL x) • Jc u x i) (fun i x => Real.exp (φL x) • Cc u x i) (fun x => fderiv ℝ φL x (retField ψ ζ a (k + m) (spaceMollify ρ E) u x) + ν * ∑ i, ‖velSlot (fderiv ℝ φL x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φL) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φL Z) * S1 u Z)
          (fun Z => Real.exp (φL Z) * S2 u Z) (fun Z => Real.exp (φL Z) * S3 u Z))
        (levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u) k ^ (1 / q))
        (levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u) (k + 1) ^ (1 / q))
        (levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u) (k + 2) ^ (1 / q)) := by
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def φL hφLdef
  have hq2 : 2 ≤ q := by linarith
  obtain ⟨hGp2, hGK, hGp0, hodd⟩ := zetaPotential_weight_hyp hψ hζ hζa
  set Gp := fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x with hGpdef
  have hGpm : Measurable Gp := hGp2.continuous.measurable
  obtain ⟨hGm, hGi, hG0⟩ := cube_dens_regular_D k m hW hψ hφ hξ hζ ha hζa hb hbpos hρ hρc hρ0 hρ1 hE hM
    hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm x ℓ d m0 hT hΨ hu
  obtain ⟨m1, hMm, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  have hgc := isC12On_continuous_slice hg hu
  have hDg := isC12On_continuous_fderiv_slice hg hu
  have hwc : Continuous (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u) := by
    unfold cubeExpMark
    exact Real.continuous_exp.comp (continuous_const.mul (hgc.sub continuous_const))
  have hLW : ∀ j m' (h' : j + m' = k + m), Integrable fun Z : Fin j → Phase1 =>
      ‖retWeight (k + m) Gp Z * markedMarginalCast j m' h'
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u) Z‖ ^ q := fun j m' h' =>
    cube_levelWeight_rpow_integrable_D hW hψ hφ hξ hζ ha hζa hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν
      hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm x ℓ d m0 hT hΨ hq2 j m' h' hu
  obtain ⟨χe, -, -, -, hED, hI1, hI2, hI3, hI4⟩ := cube_GL_smooth_integrability_all_D k m hW hψ hφ hξ
    hζ ha hζa hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp
    hlaw P₂ Bm hBm x ℓ d m0 hT hΨ hHdef hJdef hCdef hS1def hS2def hS3def hφLdef hq2
  subst hHdef hJdef hCdef hS1def hS2def hS3def hφLdef
  have hI1 := hI1 u hu
  have hI2 := hI2 u hu
  have hI3 := hI3 u hu
  have hI4 := hI4 u hu
  have hee : ∀ Z : Fin k → Phase1, Real.exp (logWeight (k + m) Gp Z) = retWeight (k + m) Gp Z :=
    fun Z => exp_logWeight hGp0 Z
  have hFe : expWt (logWeight (k + m) Gp) (cubeHc k m T
      (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
      (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) u) = fun Z => retWeight (k + m) Gp Z *
      markedMarginal k m (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u) Z :=
    funext fun Z => by simp only [expWt, hee, cubeHc, tclamp_eq hu]
  rw [hFe] at hI1 hI2 hI3 hI4 ⊢
  simp only [cubeJc, cubeCc, cubeS1c, cubeS2c, cubeS3c, tclamp_eq hu, hee] at hI1 hI2 hI3 hI4 ⊢
  have hβ : ∀ Z : Fin k → Phase1, (fderiv ℝ (logWeight (k + m) Gp) Z
      (retField ψ ζ a (k + m) (spaceMollify ρ E) u Z) +
      ν * ∑ i, ‖velSlot (fderiv ℝ (logWeight (k + m) Gp) Z) i‖ ^ 2 -
      ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ (logWeight (k + m) Gp)) Z
        (velBasis i c) (velBasis i c)) ≤ (8 * (2 + M ^ 2) + 64 * ν) * k := fun Z => by
    simpa only [velSlot, LinearIsometryEquiv.norm_map, velBasis] using
      weightBracket_le (N := k + m) hGp2 hGK hGp0 hodd (fun x => hMm u x) hν0.le hq2 Z
  have hcp : ∀ Z : Fin k → Phase1, ∑ i, ‖velSlot (fderiv ℝ (logWeight (k + m) Gp) Z) i‖ ^ 2 ≤
      64 * k := fun Z => by
    simpa only [velSlot, LinearIsometryEquiv.norm_map] using
      sum_norm_sq_velGrad_logWeight_le (N := k + m) hGp2 hGK hGp0 Z
  have hMk : Integrable fun Z => ‖retWeight (k + m) Gp Z * markedMarginal k m
      (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u)
      (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) u) Z‖ ^ q := by
    simpa only [markedMarginalCast, castPS_rfl] using hLW k m rfl
  exact cube_absorbed_data_level hψ hξ hζ hζa hb hbpos m1.continuous hGp0 hGpm hpq hq hν0 hν1 hGm
    hGi hG0 hwc (fun z => (Real.exp_pos _).le) hw hDw hD hD0 u (d := d)
    (g := cubeGpD P₂ Bm ν ρ E φ a x ℓ T) hDg hGv0 hGv hSm hS0 hDS hDS0 hqb hMk hMpos
    (fun m' h => hLW (k + 1) m' h) (fun m' h => hLW (k + 2) m' h) hβ hcp hI1 hI2 hI3 hI4 hCC hs1
    hs3 hs2 hs4

set_option linter.unusedVariables false in
set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`hbd` for the decoupled cube family, f₀-uniform** (the corresponding source passage--the corresponding source passage): `C, Cδ` depend only on
`t, r, Mf, ψ, φ, M, B` (`r` support radius, `Mf` sup bound of `f₀`), and so does the eventual
threshold in `N`; see the module docstring of `cube_absorbed_data`. -/
theorem cube_absorbed_data_D {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (h𝓕 : 𝓕 ≤ atTop) (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {t : ℝ} (ht : 0 < t) (r Mf : ℝ)
    {ψ φ : Space → ℝ} (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (M B : ℝ) (hB0 : 0 ≤ B) :
    ∃ C Cδ : ℝ, 0 ≤ C ∧ 0 ≤ Cδ ∧ ∀ᶠ N in 𝓕, ∀ {f₀ : Phase → ℝ}, IsAdmissibleDatum f₀ →
    ContDiff ℝ 2 f₀ → (∀ z, f₀ z ≤ Mf) → (∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) →
    ∀ {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ) {ζ : ℝ} (hζ : 0 < ζ) (hζa : ζ < aC N (ν N))
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B)
    {Y₀ : Ω → PS N} (hY₀ : ∀ s : ℝ, Measurable[ℱ s] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W
      (zetaAuxDrift ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) (spaceMollify ρ E) N) (noiseVec N (ν N)) Y₀
      (fun _ => ⊤) Y)
    {χ η : ℝ → ℝ} {L R p : ℝ}
    (hη : IsExcessCut η L) (hη2 : ContDiff ℝ 2 η) (hL0 : 0 ≤ L) (hχ : IsAcceptCut χ)
    (hχ2 : ContDiff ℝ 2 χ) (hR : 0 < R) (hN : 1 ≤ N) (hp : 0 ≤ p)
    (hlaw : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS (N := N) χ η R p f₀ y))
    {Ω₂ : Type u} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (Bm : NNReal → Ω₂ → Space) (hBm : IsBrownian3 P₂ Bm)
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) (hd : d = dC N (ν N) ∨ d = -dC N (ν N))
    (hm0 : m0 = ∫ y, f₀ y * presTransition P₂ Bm (ν N) (spaceMollify ρ E) 0 t
      (testH φ (aC N (ν N)) x ℓ) y)
    {Ψ : ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ s, 0 ≤ s → ∀ ω y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) (spaceMollify ρ E) N)
      (noiseVec N (ν N)) (fun r => W r ω) y s) = y),
    ∀ k ≤ N, ∀ m : ℕ, ∀ hkm : k + m = N,
    ∀ {H : ℝ → (Fin k → Phase1) → ℝ} {Jc' Cc : ℝ → (Fin k → Phase1) → Fin k → Space}
      {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
      (_hHdef : H = cubeHc k m t (fun r z => cubeDensD P ψ φ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t)))
      (_hJdef : Jc' = cubeJc ψ ζ (aC N (ν N)) k m t (fun r z => cubeDensD P ψ φ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t)))
      (_hCdef : Cc = cubeCc ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (spaceMollify ρ E) k m t (fun r z => cubeDensD P ψ φ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t)))
      (_hS1def : S1 = cubeS1c ψ ζ (aC N (ν N)) k m t (fun r z => cubeDensD P ψ φ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t)))
      (_hS2def : S2 = cubeS2c ψ ζ (aC N (ν N)) k m t (fun r z => cubeDensD P ψ φ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t)))
      (_hS3def : S3 = cubeS3c ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (spaceMollify ρ E) d (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t) k m t
        (fun r z => cubeDensD P ψ φ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t)) (cubeExpSrc (ν N) d m0 (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t)))
      {φL : (Fin k → Phase1) → ℝ}
      (_hφLdef : φL = logWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N (ν N)) x)),
      ∀ᵐ u, u ∈ Ioc 0 t → 0 < levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N (ν N)) x) (qC N : ℝ) (cubeDensD P ψ φ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ u) (cubeExpMark d m0 (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t) u) k ^ (1 / (qC N : ℝ)) →
        CubeAbsorbedData k N (qC N : ℝ) (ν N) (kappaC N (ν N)) C
          (kappaC N (ν N) * |d| * (t - u) / aC N (ν N) ^ 3)
          (|d| * bC N (ν N) * (t - u) / aC N (ν N) ^ 3)
          (Cδ * (kappaC N (ν N) * |d| * (t - u) * Jc N))
          (Cδ * ((ν N) * d ^ 2 * (t - u) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) * Jc N))
          ((qC N : ℝ) * lqRHS volume (ν N) (qC N : ℝ) (expWt φL (H u)) (fun i x => velSlot (fderiv ℝ (expWt φL (H u)) x) i) (fun i x => velSlot (fderiv ℝ φL x) i) (fun i x => Real.exp (φL x) • Jc' u x i) (fun i x => Real.exp (φL x) • Cc u x i) (fun x => fderiv ℝ φL x (retField ψ ζ (aC N (ν N)) N (spaceMollify ρ E) u x) + (ν N) * ∑ i, ‖velSlot (fderiv ℝ φL x) i‖ ^ 2 -
            (ν N) * (1 - 2 / (qC N : ℝ)) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φL) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φL Z) * S1 u Z)
            (fun Z => Real.exp (φL Z) * S2 u Z) (fun Z => Real.exp (φL Z) * S3 u Z))
          (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N (ν N)) x) (qC N : ℝ) (cubeDensD P ψ φ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ u) (cubeExpMark d m0 (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t) u) k ^ (1 / (qC N : ℝ)))
          (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N (ν N)) x) (qC N : ℝ) (cubeDensD P ψ φ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ u) (cubeExpMark d m0 (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t) u) (k + 1) ^ (1 / (qC N : ℝ)))
          (levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (aC N (ν N)) x) (qC N : ℝ) (cubeDensD P ψ φ ξ ζ (aC N (ν N)) (fun _ => bC N (ν N)) ρ E (ν N) χ η R p f₀ P₂ Bm x ℓ d t W Ψ u) (cubeExpMark d m0 (cubeGpD P₂ Bm (ν N) ρ E φ (aC N (ν N)) x ℓ t) u) (k + 2) ^ (1 / (qC N : ℝ))) := by
  have hF0 : 0 ≤ Comparison.fluxConst := ENNReal.toReal_nonneg
  obtain ⟨CG, CP, Ch, hCG, hCP, hCh, hest⟩ := cube_mark_estimates_unif.{u} (T := t) r Mf hφ M B hB0
  have hE2 : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
  refine ⟨max (max ((8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Real.exp 2) ^ 2)
      (Comparison.fluxConst * Real.exp 2 * CG)) (2 * CG),
    max (Comparison.fluxConst * Real.exp 2 * Real.exp 2 * Real.exp 2 * CP) (Real.exp 2 * CP),
    le_max_of_le_left (le_max_of_le_left (by positivity)),
    le_max_of_le_right (by positivity), ?_⟩
  filter_upwards [cube_absorbed_scalars_eventually hpos h𝓕 hL hcond Ch] with N hsc
  obtain ⟨hN1, ha, ha1, hq4, hν, hν1, hqb, hbpos, haq, hlog, hdd⟩ := hsc
  intro f₀ hf₀ hf₀2 hMf hr Ω mΩ P ℱ _ W hW ξ hξ ζ hζ hζa ρ hρ hρc hρ0 hρ1 E DE hE hM' hB' Y₀ hY₀ Y hY χ η L R p hη hη2
    hL0 hχ hχ2 hR hN hp hlaw Ω₂ _ P₂ _ Bm hBm x ℓ d m0 hd hm0 Ψ hΨ k hk m hkm H Jc' Cc S1 S2 S3
    hHdef hJdef hCdef hS1def hS2def hS3def φL hφLdef
  subst hkm
  refine ae_of_all _ fun u hu hMpos => ?_
  have hut : u ∈ Icc 0 t := ⟨hu.1.le, hu.2⟩
  have hq1 : 1 < (qC (k + m) : ℝ) := by linarith
  have hJ : 0 ≤ Jc (k + m) := le_trans (Real.log_nonneg (by
    rw [le_div_iff₀ ha]; linarith)) hlog
  have hlog0 : 0 ≤ Real.log (2 / aC (k + m) (ν (k + m))) := Real.log_nonneg (by
    rw [le_div_iff₀ ha]; linarith)
  have hτ : 0 ≤ t - u := by linarith [hu.2]
  obtain ⟨hg, hDg, hw, hGv, hDw, hD, hSm, hS0, hDS⟩ := hest hf₀ hMf hr P₂ Bm hBm (ν (k + m)) ⟨hν.le, hν1⟩ ρ E DE
    hρ hρc hρ0 hρ1 hE hM' hB' (aC (k + m) (ν (k + m))) ha ha1 t ⟨ht.le, le_rfl⟩ ht x ℓ d m0 hm0
    (hdd d hd) u hut (qC (k + m) : ℝ) hq1
  have hκ0 : 0 ≤ kappaC (k + m) (ν (k + m)) := Real.rpow_nonneg ha.le _
  have hpq := holderConjugate_div_sub_one hq1
  have hd0 : 0 ≤ |d| := abs_nonneg d
  have hb0 := hbpos.le
  have ha3 : 0 ≤ (aC (k + m) (ν (k + m)) ^ 3)⁻¹ := by positivity
  have hCmax1 : (8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Real.exp 2) ^ 2 ≤
      max (max ((8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Real.exp 2) ^ 2)
      (Comparison.fluxConst * Real.exp 2 * CG)) (2 * CG) :=
    le_max_of_le_left (le_max_left _ _)
  have hCmax2 : Comparison.fluxConst * Real.exp 2 * CG ≤
      max (max ((8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Real.exp 2) ^ 2)
      (Comparison.fluxConst * Real.exp 2 * CG)) (2 * CG) :=
    le_max_of_le_left (le_max_right _ _)
  have hCmax3 : 2 * CG ≤
      max (max ((8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Real.exp 2) ^ 2)
      (Comparison.fluxConst * Real.exp 2 * CG)) (2 * CG) := le_max_right _ _
  have hD1 : Comparison.fluxConst * Real.exp 2 * Real.exp 2 * Real.exp 2 * CP ≤
      max (Comparison.fluxConst * Real.exp 2 * Real.exp 2 * Real.exp 2 * CP) (Real.exp 2 * CP) :=
    le_max_left _ _
  have hD2 : Real.exp 2 * CP ≤
      max (Comparison.fluxConst * Real.exp 2 * Real.exp 2 * Real.exp 2 * CP) (Real.exp 2 * CP) :=
    le_max_right _ _
  set C := max (max ((8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Real.exp 2) ^ 2)
      (Comparison.fluxConst * Real.exp 2 * CG)) (2 * CG) with hCdef'
  set Cδ := max (Comparison.fluxConst * Real.exp 2 * Real.exp 2 * Real.exp 2 * CP)
    (Real.exp 2 * CP) with hCδdef
  have hw' : ∀ z, |cubeExpMark d m0 (cubeGpD P₂ Bm (ν (k + m)) ρ E φ (aC (k + m) (ν (k + m))) x ℓ t) u z| ≤
      Real.exp 2 := fun z => by
    rw [abs_of_nonneg (hw z).1]; exact (hw z).2
  have hq0 : (0 : ℝ) < (qC (k + m) : ℝ) := by linarith
  have hGv0 : 0 ≤ CG * (t - u) * (aC (k + m) (ν (k + m)) ^ 3)⁻¹ :=
    mul_nonneg (mul_nonneg hCG hτ) ha3
  have hD0 : 0 ≤ |d| * Real.exp 2 * (CP * (t - u) * aC (k + m) (ν (k + m)) ^ (-3 / (qC (k + m) : ℝ)) *
      Real.log (2 / aC (k + m) (ν (k + m)))) :=
    mul_nonneg (mul_nonneg hd0 hE2) (mul_nonneg (mul_nonneg (mul_nonneg hCP hτ)
      (Real.rpow_nonneg ha.le _)) hlog0)
  have hDS0 : 0 ≤ ν (k + m) * d ^ 2 * Real.exp 2 * (CP * (t - u) ^ 2 *
      aC (k + m) (ν (k + m)) ^ (-3 - 3 / (qC (k + m) : ℝ)) *
      Real.log (2 / aC (k + m) (ν (k + m)))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hν.le (sq_nonneg d)) hE2) (mul_nonneg (mul_nonneg
      (mul_nonneg hCP (sq_nonneg _)) (Real.rpow_nonneg ha.le _)) hlog0)
  have hAe : 0 ≤ kappaC (k + m) (ν (k + m)) * |d| * (t - u) / aC (k + m) (ν (k + m)) ^ 3 := by
    have := pow_pos ha 3
    positivity
  have hs1 : Comparison.fluxConst * Comparison.kappa (aC (k + m) (ν (k + m))) (qC (k + m) : ℝ) *
      (|d| * Real.exp 2 * (CG * (t - u) * (aC (k + m) (ν (k + m)) ^ 3)⁻¹)) ≤
      C * (kappaC (k + m) (ν (k + m)) * |d| * (t - u) / aC (k + m) (ν (k + m)) ^ 3) := by
    have e : Comparison.fluxConst * Comparison.kappa (aC (k + m) (ν (k + m))) (qC (k + m) : ℝ) *
        (|d| * Real.exp 2 * (CG * (t - u) * (aC (k + m) (ν (k + m)) ^ 3)⁻¹)) =
        (Comparison.fluxConst * Real.exp 2 * CG) *
          (kappaC (k + m) (ν (k + m)) * |d| * (t - u) / aC (k + m) (ν (k + m)) ^ 3) := by
      rw [div_eq_mul_inv]; show Comparison.fluxConst * kappaC (k + m) (ν (k + m)) * _ = _; ring
    rw [e]; exact mul_le_mul_of_nonneg_right hCmax2 hAe
  have hs3 : 2 * |d| * bC (k + m) (ν (k + m)) * (CG * (t - u) * (aC (k + m) (ν (k + m)) ^ 3)⁻¹) ≤
      C * (|d| * bC (k + m) (ν (k + m)) * (t - u) / aC (k + m) (ν (k + m)) ^ 3) := by
    have e : 2 * |d| * bC (k + m) (ν (k + m)) * (CG * (t - u) * (aC (k + m) (ν (k + m)) ^ 3)⁻¹) =
        (2 * CG) * (|d| * bC (k + m) (ν (k + m)) * (t - u) / aC (k + m) (ν (k + m)) ^ 3) := by
      rw [div_eq_mul_inv]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hCmax3 (by
      have := pow_pos ha 3
      positivity)
  have hs2 : Comparison.fluxConst * Real.exp 2 * Comparison.kappa (aC (k + m) (ν (k + m)))
      (qC (k + m) : ℝ) * (|d| * Real.exp 2 * (CP * (t - u) *
        aC (k + m) (ν (k + m)) ^ (-3 / (qC (k + m) : ℝ)) *
        Real.log (2 / aC (k + m) (ν (k + m))))) ≤
      Cδ * (kappaC (k + m) (ν (k + m)) * |d| * (t - u) * Jc (k + m)) := by
    have e1 : Comparison.fluxConst * Real.exp 2 * Comparison.kappa (aC (k + m) (ν (k + m)))
        (qC (k + m) : ℝ) * (|d| * Real.exp 2 * (CP * (t - u) *
          aC (k + m) (ν (k + m)) ^ (-3 / (qC (k + m) : ℝ)) *
          Real.log (2 / aC (k + m) (ν (k + m))))) =
        (Comparison.fluxConst * Real.exp 2 * kappaC (k + m) (ν (k + m)) * |d| * Real.exp 2 * CP *
          (t - u)) * (aC (k + m) (ν (k + m)) ^ (-3 / (qC (k + m) : ℝ)) *
          Real.log (2 / aC (k + m) (ν (k + m)))) := by
      show Comparison.fluxConst * Real.exp 2 * kappaC (k + m) (ν (k + m)) * _ = _; ring
    have hn : 0 ≤ Comparison.fluxConst * Real.exp 2 * kappaC (k + m) (ν (k + m)) * |d| *
        Real.exp 2 * CP * (t - u) := by
      have := hCP; have := hκ0; positivity
    have e2 : (Comparison.fluxConst * Real.exp 2 * kappaC (k + m) (ν (k + m)) * |d| * Real.exp 2 *
        CP * (t - u)) * (Real.exp 2 * Jc (k + m)) =
        (Comparison.fluxConst * Real.exp 2 * Real.exp 2 * Real.exp 2 * CP) *
          (kappaC (k + m) (ν (k + m)) * |d| * (t - u) * Jc (k + m)) := by ring
    rw [e1]
    calc _ ≤ (Comparison.fluxConst * Real.exp 2 * kappaC (k + m) (ν (k + m)) * |d| * Real.exp 2 *
          CP * (t - u)) * (Real.exp 2 * Jc (k + m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul haq hlog hlog0 hE2) hn
      _ = _ := e2
      _ ≤ _ := mul_le_mul_of_nonneg_right hD1 (by have := hκ0; positivity)
  have hs4 : ν (k + m) * d ^ 2 * Real.exp 2 * (CP * (t - u) ^ 2 *
      aC (k + m) (ν (k + m)) ^ (-3 - 3 / (qC (k + m) : ℝ)) *
      Real.log (2 / aC (k + m) (ν (k + m)))) ≤
      Cδ * (ν (k + m) * d ^ 2 * (t - u) ^ 2 *
        aC (k + m) (ν (k + m)) ^ (-3 - 3 / (qC (k + m) : ℝ)) * Jc (k + m)) := by
    have hr := Real.rpow_nonneg ha.le (-3 - 3 / (qC (k + m) : ℝ))
    have hn : 0 ≤ ν (k + m) * d ^ 2 * (t - u) ^ 2 *
        aC (k + m) (ν (k + m)) ^ (-3 - 3 / (qC (k + m) : ℝ)) := by
      have := hν.le; positivity
    calc _ = (Real.exp 2 * CP) * (ν (k + m) * d ^ 2 * (t - u) ^ 2 *
          aC (k + m) (ν (k + m)) ^ (-3 - 3 / (qC (k + m) : ℝ)) *
          Real.log (2 / aC (k + m) (ν (k + m)))) := by ring
      _ ≤ (Real.exp 2 * CP) * (ν (k + m) * d ^ 2 * (t - u) ^ 2 *
          aC (k + m) (ν (k + m)) ^ (-3 - 3 / (qC (k + m) : ℝ)) * Jc (k + m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hn) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hD2 (mul_nonneg hn hJ)
  exact cube_absorbed_data_time_D k m hW hψ hφ hξ hζ ha hζa (b := fun _ => bC (k + m) (ν (k + m)))
    continuous_const (fun _ => hbpos) hρ hρc hρ0 hρ1 hE hM' hB' hB0 hν.le hY₀ hY hf₀ hf₀2 hη hη2
    hL0 hχ hχ2 hR hN hp hlaw P₂ Bm hBm x ℓ d m0 ht hΨ hut hpq hq4 hν hν1 hg hw' hDw hD hD0 hGv0
    hGv hSm hS0 hDS hDS0 hqb hMpos hCmax1 hs1 hs3 hs2 hs4 hHdef hJdef hCdef hS1def hS2def hS3def
    hφLdef

end TerminalFieldCoulomb.Cube
