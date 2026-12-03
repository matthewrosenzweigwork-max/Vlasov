import Mathlib
import TerminalFieldCoulomb.Cube.Dec.Defs
import TerminalFieldCoulomb.Cube.Dec.PathPotential
import TerminalFieldCoulomb.Cube.Dec.WeakChain
import TerminalFieldCoulomb.Cube.Dec.LqFamily
import TerminalFieldCoulomb.Cube.Dec.ConcreteAll
import TerminalFieldCoulomb.Cube.CubeGLSmoothIntegrability

/-!
# Decoupled smooth `L^q` identity chain (A92 refactor, STAGE 6)

`cube_smooth_obligations_D`, `cube_lq_integrated_identity_lqRHS_smooth_D`,
`cube_lq_integrated_identity_lqRHS_smooth_maj_D`, `cube_lq_integrated_identity_GL_smooth_D`,
`cube_GL_smooth_integrability_D`: the registered statements with the test mollifier `φ`
independent of the drift/clip mollifier `ψ` (`cubeDensD`, `cubeGpD`); a registered local test
function named `φ` is renamed `φL`.  Proofs: the registered proofs with test-side slots switched.
-/


namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Prep

universe u

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Regularity and joint-measurability obligations of the cube `L^q` identity at smooth data**
(A75 items 1 and 2): `hHc`, `hHd`, `hH2`, `hJm`, `hCm`, `hS1`, `hS2`, `hS3` for the clamped
families `cubeHc, cubeJc, cubeCc, cubeS1c, cubeS2c, cubeS3c`. -/
theorem cube_smooth_obligations_D
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] (k m : ℕ)
    {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ φ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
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
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) s)) ∧
    Continuous (uncurry (cubeHc k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))) ∧
    Continuous (fun q : ℝ × (Fin k → Phase1) => fderiv ℝ (cubeHc k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) q.1) q.2)) ∧
    (∀ i, Measurable fun q : ℝ × (Fin k → Phase1) => cubeJc ψ ζ a k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) q.1 q.2 i) ∧
    (∀ i, Measurable fun q : ℝ × (Fin k → Phase1) => cubeCc ψ ξ a b (spaceMollify ρ E) k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) q.1 q.2 i) ∧
    (Measurable fun q : ℝ × (Fin k → Phase1) => cubeS1c ψ ζ a k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) q.1 q.2) ∧
    (Measurable fun q : ℝ × (Fin k → Phase1) => cubeS2c ψ ζ a k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) q.1 q.2) ∧
    (Measurable fun q : ℝ × (Fin k → Phase1) =>
      cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T))
        (cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) q.1 q.2) := by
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
  obtain ⟨hgC, hgbw, Bg, hgB, hDgB⟩ := cube_presTransition_mark hφ hρ hρc hρ0 hρ1 hE hM hB hB0 ha x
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
  obtain ⟨e₀, e₁, e₂, f₀', f₁, f₂, hreg⟩ := cube_smooth_regularity_concrete_all_D k m hW hψ hφ hξ hζ ha
    hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 ν hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN P₂ Bm hBm x ℓ d hT.le
    Bw 0
  have hslice : ∀ s ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (markedMarginal k m
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) s)) ∧
      (∀ Zk, ‖fderiv ℝ (markedMarginal k m
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) s)) Zk‖ ≤ e₁) ∧
      (∀ Zk, ‖fderiv ℝ (fderiv ℝ (markedMarginal k m
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) s))) Zk‖ ≤ e₂) := fun s hs => by
    obtain ⟨h1, -, h3, h4⟩ := (hreg hs (Ψ s) (fun ω y => (hΨ s hs.1 ω).2 y) (hΨm s hs.1)
      (w := cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) s)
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

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **The integrated weighted `L^q` identity at the cube family, smooth data** (A72 step 6, A75
items 1, 2, 4): see the module docstring. -/
theorem cube_lq_integrated_identity_lqRHS_smooth_D
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] (k m : ℕ)
    {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ φ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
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
      (_hHdef : H = cubeHc k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hJdef : Jc = cubeJc ψ ζ a k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hCdef : Cc = cubeCc ψ ξ a b (spaceMollify ρ E) k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS1def : S1 = cubeS1c ψ ζ a k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS2def : S2 = cubeS2c ψ ζ a k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS3def : S3 = cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) (cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
    {Mj : ℝ → (Fin k → Phase1) → ℝ} (_hMc : Continuous (uncurry Mj))
    (_hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jc r Z i‖ ≤ Mj r Z ∧ ‖Cc r Z i‖ ≤ Mj r Z) ∧ |S1 r Z| ≤ Mj r Z ∧ |S2 r Z| ≤ Mj r Z ∧
        |S3 r Z| ≤ Mj r Z)
    {φL : (Fin k → Phase1) → ℝ} (_hφL : ContDiff ℝ 2 φL) {q : ℝ} (_hq : 2 ≤ q)
    {χe : ℕ → (Fin k → Phase1) → ℝ} (_hχe : ∀ n, ContDiff ℝ 2 (χe n))
    (_hχec : ∀ n, HasCompactSupport (χe n)) (_hχe0 : ∀ n z, 0 ≤ χe n z)
    (_hED : ExhaustionData (volume : Measure (Fin k → Phase1)) T χe
      (fun t z => (Real.exp (φL z) * H t z) ^ q)
      (fun r => lqA' ν φL (H r) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))
      (fun n r => lqBd' ν φL (H r) (χe n) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)))
    (_hI1 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φL (H r) x ^ (q - 2) *
      ∑ i, ‖velSlot (fderiv ℝ (expWt φL (H r)) x) i‖ ^ 2) (volume : Measure (Fin k → Phase1)))
    (_hI2 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φL (H r) x ^ q *
      (fun x => fderiv ℝ φL x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φL x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φL) x (velBasis i c) (velBasis i c)) x) (volume : Measure (Fin k → Phase1)))
    (_hI3 : ∀ r ∈ Icc 0 T, ∀ i, Integrable (fun x =>
      (q - 1) * expWt φL (H r) x ^ (q - 2) * ⟪velSlot (fderiv ℝ (expWt φL (H r)) x) i,
        Real.exp (φL x) • Jc r x i + Real.exp (φL x) • Cc r x i⟫ +
      expWt φL (H r) x ^ (q - 1) * ⟪velSlot (fderiv ℝ φL x) i,
        Real.exp (φL x) • Jc r x i + Real.exp (φL x) • Cc r x i⟫) (volume : Measure (Fin k → Phase1)))
    (_hI4 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φL (H r) x ^ (q - 1) *
      (Real.exp (φL x) * S1 r x + Real.exp (φL x) * S2 r x + Real.exp (φL x) * S3 r x))
      (volume : Measure (Fin k → Phase1)))
    ,    ∀ t ∈ Icc 0 T, ∫ x, (Real.exp (φL x) * H t x) ^ q =
      (∫ x, (Real.exp (φL x) * H 0 x) ^ q) +
        ∫ r in (0 : ℝ)..t, q * lqRHS volume ν q (expWt φL (H r)) (fun i x => velSlot (fderiv ℝ (expWt φL (H r)) x) i) (fun i x => velSlot (fderiv ℝ φL x) i) (fun i x => Real.exp (φL x) • Jc r x i) (fun i x => Real.exp (φL x) • Cc r x i) (fun x => fderiv ℝ φL x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φL x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φL) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φL Z) * S1 r Z)
          (fun Z => Real.exp (φL Z) * S2 r Z) (fun Z => Real.exp (φL Z) * S3 r Z)  := by
  obtain ⟨Ψ, h1, h2, hall⟩ := cube_lq_integrated_identity_lqRHS_D k m hW hψ hφ hξ hζ ha hb hbpos hρ hρc
    hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hη hL hχ hR hN hp hlaw P₂ Bm hBm x ℓ d m0 hT
  refine ⟨Ψ, h1, h2, ?_⟩
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def Mj hMc hbd φL hφL q hq χe hχe hχec
    hχe0 hED hI1 hI2 hI3 hI4
  subst hHdef hJdef hCdef hS1def hS2def hS3def
  obtain ⟨⟨hH2', hHc', hHd'⟩, hJm', hCm', hS1', hS2', hS3'⟩ := cube_smooth_obligations_D k m hW hψ hφ
    hξ hζ ha hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp
    hlaw P₂ Bm hBm x ℓ d m0 hT Ψ h1 h2
  exact hall rfl rfl rfl rfl rfl rfl hHc' hHd' hH2' hJm' hCm' hS1' hS2' hS3' hMc hbd hφL hq hχe hχec
    hχe0 hED hI1 hI2 hI3 hI4

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **The integrated weighted `L^q` identity at the cube family, smooth data, majorant
discharged** (A75 items 3, 4): see the module docstring. -/
theorem cube_lq_integrated_identity_lqRHS_smooth_maj_D
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] (k m : ℕ)
    {W : ℝ≥0 → Ω → Fin (k + m) × Fin 3 → ℝ} (hW : HRS.IsBrownianFiltration P ℱ W)
    {ψ φ : Space → ℝ} {ξ : ℝ → ℝ}
    (hψ : IsRadialMollifier ψ) (hφ : IsRadialMollifier φ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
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
      (_hHdef : H = cubeHc k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hJdef : Jc = cubeJc ψ ζ a k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hCdef : Cc = cubeCc ψ ξ a b (spaceMollify ρ E) k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS1def : S1 = cubeS1c ψ ζ a k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS2def : S2 = cubeS2c ψ ζ a k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
      (_hS3def : S3 = cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) (cubeExpSrc ν d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)))
    {φL : (Fin k → Phase1) → ℝ} (_hφL : ContDiff ℝ 2 φL) {q : ℝ} (_hq : 2 ≤ q)
    {χe : ℕ → (Fin k → Phase1) → ℝ} (_hχe : ∀ n, ContDiff ℝ 2 (χe n))
    (_hχec : ∀ n, HasCompactSupport (χe n)) (_hχe0 : ∀ n z, 0 ≤ χe n z)
    (_hED : ExhaustionData (volume : Measure (Fin k → Phase1)) T χe
      (fun t z => (Real.exp (φL z) * H t z) ^ q)
      (fun r => lqA' ν φL (H r) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q))
      (fun n r => lqBd' ν φL (H r) (χe n) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun x => q * x ^ (q - 1)) (fun x => (q - 2) * x ^ q) (fun x => (q - 1) * x ^ q)))
    (_hI1 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φL (H r) x ^ (q - 2) *
      ∑ i, ‖velSlot (fderiv ℝ (expWt φL (H r)) x) i‖ ^ 2) (volume : Measure (Fin k → Phase1)))
    (_hI2 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φL (H r) x ^ q *
      (fun x => fderiv ℝ φL x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φL x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φL) x (velBasis i c) (velBasis i c)) x) (volume : Measure (Fin k → Phase1)))
    (_hI3 : ∀ r ∈ Icc 0 T, ∀ i, Integrable (fun x =>
      (q - 1) * expWt φL (H r) x ^ (q - 2) * ⟪velSlot (fderiv ℝ (expWt φL (H r)) x) i,
        Real.exp (φL x) • Jc r x i + Real.exp (φL x) • Cc r x i⟫ +
      expWt φL (H r) x ^ (q - 1) * ⟪velSlot (fderiv ℝ φL x) i,
        Real.exp (φL x) • Jc r x i + Real.exp (φL x) • Cc r x i⟫) (volume : Measure (Fin k → Phase1)))
    (_hI4 : ∀ r ∈ Icc 0 T, Integrable (fun x => expWt φL (H r) x ^ (q - 1) *
      (Real.exp (φL x) * S1 r x + Real.exp (φL x) * S2 r x + Real.exp (φL x) * S3 r x))
      (volume : Measure (Fin k → Phase1)))
    ,    ∀ t ∈ Icc 0 T, ∫ x, (Real.exp (φL x) * H t x) ^ q =
      (∫ x, (Real.exp (φL x) * H 0 x) ^ q) +
        ∫ r in (0 : ℝ)..t, q * lqRHS volume ν q (expWt φL (H r)) (fun i x => velSlot (fderiv ℝ (expWt φL (H r)) x) i) (fun i x => velSlot (fderiv ℝ φL x) i) (fun i x => Real.exp (φL x) • Jc r x i) (fun i x => Real.exp (φL x) • Cc r x i) (fun x => fderiv ℝ φL x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φL x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φL) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φL Z) * S1 r Z)
          (fun Z => Real.exp (φL Z) * S2 r Z) (fun Z => Real.exp (φL Z) * S3 r Z)  := by
  obtain ⟨Ψ, h1, h2, hall⟩ := cube_lq_integrated_identity_lqRHS_smooth_D k m hW hψ hφ hξ hζ ha hb
    hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm
    x ℓ d m0 hT
  refine ⟨Ψ, h1, h2, ?_⟩
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def φL hφL q hq χe hχe hχec hχe0 hED
    hI1 hI2 hI3 hI4
  subst hHdef hJdef hCdef hS1def hS2def hS3def
  obtain ⟨m1, m2, -, -, -, -, -, -, -, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨c₀, c₁, c₂, hV⟩ := pathPotential_presTransition_hyps_testHD.{u} hψ hφ hξ ha (k + m) hρ hρc
    hρ0 hρ1 hE hM hB hB0 hT.le hb hbpos
  obtain ⟨-, hVm, -, hV0, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  have hG₀m : Measurable (preparedDensityPS (N := k + m) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  obtain ⟨M₀, hM₀⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p) hf₀ hη
    hL hχ hR hN).1
  obtain ⟨R', hR'0, hR'⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p)
    hf₀ hη hL hχ hR hN).2
  obtain ⟨hgC, hgbw, Bg, hgB, hDgB⟩ := cube_presTransition_mark hφ hρ hρc hρ0 hρ1 hE hM hB hB0 ha x
    ℓ hT P₂ Bm hBm hν
  obtain ⟨C, hC0, hCb⟩ := cube_majorant_bounds (ψ := ψ) (ξ := ξ) (ζ := ζ) (a := a) (b := b)
    (E := spaceMollify ρ E) (T := T) (d := d) (m0 := m0) (ν := ν) (k := k) (m := m) hψ hξ hζ ha hb
    hbpos hT hν hgC hgB hDgB
    (G := cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
    (fun s hs => pathWeightedDens_integrable hW hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField m2 ν
      hG₀m hM₀ hR'0 hR' d hT.le hVm hV0 hs (Ψ s) (fun ω y => (h1 s hs.1 ω).2 y) (h2 s hs.1))
    (fun s y => pathWeightedDens_nonneg P (preparedDensityPS_nonneg hf₀ hχ hp) _ _ _ _ _ _ _ y)
  obtain ⟨⟨-, hHc', -⟩, -⟩ := cube_smooth_obligations_D k m hW hψ hφ
    hξ hζ ha hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp
    hlaw P₂ Bm hBm x ℓ d m0 hT Ψ h1 h2
  exact hall rfl rfl rfl rfl rfl rfl (Mj := fun r Z => C * cubeHc k m T
    (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
    (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r Z)
    (continuous_const.mul hHc') (fun r hr => hCb r hr) hφL hq hχe hχec hχe0 hED hI1 hI2 hI3 hI4

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **The integrated weighted `L^q` identity at the cube family, smooth data, source weight
`G_L`** (A79 Step 1): see the module docstring. -/
theorem cube_lq_integrated_identity_GL_smooth_D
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
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m),
      (∀ s, 0 ≤ s → ∀ ω, MeasurePreserving (Ψ s ω) volume volume ∧
        ∀ y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m))
          (noiseVec (k + m) ν) (fun r => W r ω) y s) = y) ∧
      (∀ s, 0 ≤ s → Measurable fun q : Ω × PS (k + m) => Ψ s q.1 q.2) ∧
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
  obtain ⟨Ψ, h1, h2, hall⟩ := cube_lq_integrated_identity_lqRHS_smooth_maj_D k m hW hψ hφ hξ hζ ha hb
    hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm
    x ℓ d m0 hT
  refine ⟨Ψ, h1, h2, ?_⟩
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def φL hφLdef q hq
  subst hHdef hJdef hCdef hS1def hS2def hS3def hφLdef
  obtain ⟨m1, m2, -, -, -, -, -, -, -, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨c₀, c₁, c₂, hV⟩ := pathPotential_presTransition_hyps_testHD.{u} hψ hφ hξ ha (k + m) hρ hρc
    hρ0 hρ1 hE hM hB hB0 hT.le hb hbpos
  obtain ⟨-, hVm, -, hV0, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  have hG₀m : Measurable (preparedDensityPS (N := k + m) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  obtain ⟨M₀, hM₀⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p) hf₀ hη
    hL hχ hR hN).1
  obtain ⟨R', hR'0, hR'⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p)
    hf₀ hη hL hχ hR hN).2
  obtain ⟨hgC, hgbw, Bg, hgB, hDgB⟩ := cube_presTransition_mark hφ hρ hρc hρ0 hρ1 hE hM hB hB0 ha x
    ℓ hT P₂ Bm hBm hν
  have hGi : ∀ s ∈ Icc (0 : ℝ) T, Integrable (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s) :=
    fun s hs => pathWeightedDens_integrable hW hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField m2 ν
      hG₀m hM₀ hR'0 hR' d hT.le hVm hV0 hs (Ψ s) (fun ω y => (h1 s hs.1 ω).2 y) (h2 s hs.1)
  have hG0 : ∀ s y, 0 ≤ cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s y := fun s y =>
    pathWeightedDens_nonneg P (preparedDensityPS_nonneg hf₀ hχ hp) _ _ _ _ _ _ _ y
  obtain ⟨Cm, hCm0, hCb⟩ := cube_majorant_bounds (ψ := ψ) (ξ := ξ) (ζ := ζ) (a := a) (b := b)
    (E := spaceMollify ρ E) (T := T) (d := d) (m0 := m0) (ν := ν) (k := k) (m := m) hψ hξ hζ ha hb
    hbpos hT hν hgC hgB hDgB
    (G := cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) hGi hG0
  obtain ⟨⟨hH2', hHc', hHd'⟩, hJm', hCm', hS1', hS2', hS3'⟩ := cube_smooth_obligations_D k m hW hψ hφ
    hξ hζ ha hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp
    hlaw P₂ Bm hBm x ℓ d m0 hT Ψ h1 h2
  obtain ⟨Bw, BS, hB1, -, -, -⟩ := cubeExpMark_bounds hT hν hgC hgB hDgB d m0
  have hwg := isC12On_cubeExpMark (d := d) (m := m0) hT hgC
  obtain ⟨e₀, e₁, e₂, f₀', f₁, f₂, hreg⟩ := cube_smooth_regularity_concrete_all_D k m hW hψ hφ hξ hζ ha
    hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 ν hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN P₂ Bm hBm x ℓ d hT.le
    Bw (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2)
  obtain ⟨e₀', e₁', e₂', g₀', g₁', g₂', hreg'⟩ := cube_smooth_regularity_concrete_all_D k m hW hψ hφ hξ
    hζ ha hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 ν hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN P₂ Bm hBm x ℓ d
    hT.le Bw ⌈16 * (k : ℝ) * q⌉₊
  have hcl : ∀ r ∈ Icc (0 : ℝ) T, cubeHc k m T
      (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
      (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r =
      markedMarginal k m (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) r) := fun r hr => by
    funext Z; simp only [cubeHc, tclamp_eq hr]
  have hs1 : ∀ r ∈ Icc (0 : ℝ) T, (∀ Z, ‖cubeHc k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r Z‖ ≤ e₀) ∧
      (∀ Z, ‖fderiv ℝ (cubeHc k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r) Z‖ ≤ e₁) ∧
      (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2)) * ‖cubeHc k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r Zk‖ₑ ≤ ENNReal.ofReal f₀') ∧
      (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2)) * ‖fderiv ℝ
        (cubeHc k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r) Zk‖ₑ ≤ ENNReal.ofReal f₁) := by
    intro r hr
    rw [hcl r hr]
    obtain ⟨⟨-, k1, k2, -⟩, k3, k4, -⟩ := hreg hr (Ψ r) (fun ω y => (h1 r hr.1 ω).2 y)
      (h2 r hr.1) (w := cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) r)
      (isC12On_continuous_slice hwg hr).measurable (fun z => hB1 r hr z)
    exact ⟨k1, k2, k3, k4⟩
  have hs2 : ∀ r ∈ Icc (0 : ℝ) T, (∀ Z, ‖cubeHc k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r Z‖ ≤ e₀') ∧
      (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ ⌈16 * (k : ℝ) * q⌉₊) * ‖cubeHc k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r Zk‖ₑ ≤ ENNReal.ofReal g₀') := by
    intro r hr
    rw [hcl r hr]
    obtain ⟨⟨-, k1, -, -⟩, k3, -, -⟩ := hreg' hr (Ψ r) (fun ω y => (h1 r hr.1 ω).2 y)
      (h2 r hr.1) (w := cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) r)
      (isC12On_continuous_slice hwg hr).measurable (fun z => hB1 r hr z)
    exact ⟨k1, k3⟩
  have hH0 : ∀ r ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ cubeHc k m T
      (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
      (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r Z := fun r hr Z =>
    markedMarginal_nonneg k m (hG0 _) (fun z => (Real.exp_pos _).le) Z
  obtain ⟨hGp, hGK, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  obtain ⟨BK, -, hBK⟩ := exists_norm_kLoc_le hψ hζ ha
  obtain ⟨BG, hGB⟩ := exists_pairPot_le hψ hζ ha
  have hBG : 0 ≤ BG := (hGp0 0).trans (hGB 0)
  have hBK0 : 0 ≤ BK := (norm_nonneg _).trans (hBK 0)
  have hφL := contDiff_logWeight (N := k + m) (k := k) hGp hGp0
  obtain ⟨χe, Cχ, hCχ, hχe, hχec, hχe0, hχe1, hχeD, hχet⟩ :=
    exists_cutoff_family_fd (X := Fin k → Phase1)
  have hiu : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun z : Fin k → Phase1 =>
      (Real.exp (logWeight (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) z) *
        cubeHc k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
          (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) t z) ^ q) := by
    intro t ht
    obtain ⟨Cr, -, hCr⟩ := integrable_retWeight_rpow (N := k + m) (k := k)
      (G := fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) hGp0 hGB
      hGp.continuous.measurable (CH := max e₀' 0) (le_max_right _ _) (s := q) (by linarith) 0
    have := (hCr (hH2' t).continuous.measurable (hH0 t ht)
      (fun Z => ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (hs2 t ht).1 Z)).trans
        (le_max_left _ _)) (c := max g₀' 0) (le_max_right _ _)
      ((hs2 t ht).2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))).1
    simpa [exp_logWeight hGp0] using this
  obtain ⟨hED, hI1, hI2, hI3, hI4⟩ := cubeExh_of_data (N := k + m) (ν := ν) (ψ := ψ) (ζ := ζ)
    (a := a) (E := spaceMollify ρ E) (ME := M) (K := BK) hψ hζ ha m1.continuous m2
    hBK hν hT.le hq (n := 16 * k)
    (A := (2 + 2 * k * BG) ^ (8 * k)) (L := 32 * k + 32 * (k : ℝ) ^ 2 * BK) (M := 48 * k)
    (c0 := e₀) (c1 := e₁) (dH := max f₀' 0) (dD := max f₁ 0) (Cm := Cm)
    (by positivity) (by positivity) (by positivity) hCm0 (le_max_right _ _) (le_max_right _ _)
    hφL (fun Z => by rw [exp_logWeight hGp0]; exact retWeight_le_poly hGp0 hGB Z)
    (norm_fderiv_logWeight_le_lin hGp hGK hGp0 hBK) (abs_velLap_logWeight_le hGp hGK hGp0)
    hH2' hHc' hHd' (fun r hr => hH0 r hr) (fun r hr => (hs1 r hr).1) (fun r hr => (hs1 r hr).2.1)
    (fun r hr => (hs1 r hr).2.2.1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    (fun r hr => (hs1 r hr).2.2.2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    hJm' hCm' hS1' hS2' hS3' (fun r hr => hCb r hr) hiu hχe hχec hχe0 hχe1 hχet hCχ hχeD
  exact hall rfl rfl rfl rfl rfl rfl hφL hq hχe hχec hχe0 hED hI1 hI2 hI3 hI4

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Integrability data for the cube weighted `L^q` identity** (A82 advisory): see the module docstring. -/
theorem cube_GL_smooth_integrability_D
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
    (x : Space) (ℓ : Fin 3) (d m0 : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ Ψ : ℝ → Ω → PS (k + m) ≃ₜ PS (k + m),
      (∀ s, 0 ≤ s → ∀ ω, MeasurePreserving (Ψ s ω) volume volume ∧
        ∀ y, Ψ s ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b (spaceMollify ρ E) (k + m))
          (noiseVec (k + m) ν) (fun r => W r ω) y s) = y) ∧
      (∀ s, 0 ≤ s → Measurable fun q : Ω × PS (k + m) => Ψ s q.1 q.2) ∧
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
  obtain ⟨Ψ, h1, h2, -⟩ := cube_lq_integrated_identity_lqRHS_smooth_maj_D k m hW hψ hφ hξ hζ ha hb
    hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm
    x ℓ d m0 hT
  refine ⟨Ψ, h1, h2, ?_⟩
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def φL hφLdef q hq
  subst hHdef hJdef hCdef hS1def hS2def hS3def hφLdef
  obtain ⟨m1, m2, -, -, -, -, -, -, -, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  obtain ⟨c₀, c₁, c₂, hV⟩ := pathPotential_presTransition_hyps_testHD.{u} hψ hφ hξ ha (k + m) hρ hρc
    hρ0 hρ1 hE hM hB hB0 hT.le hb hbpos
  obtain ⟨-, hVm, -, hV0, -, -⟩ := hV P₂ Bm hBm ν x ℓ
  have hG₀m : Measurable (preparedDensityPS (N := k + m) χ η R p f₀) :=
    (continuous_preparedDensityPS hf₀ hη hL hχ hR hN).measurable
  obtain ⟨M₀, hM₀⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p) hf₀ hη
    hL hχ hR hN).1
  obtain ⟨R', hR'0, hR'⟩ := (preparedDensityPS_bdd_supp (N := k + m) (χ := χ) (η := η) (p := p)
    hf₀ hη hL hχ hR hN).2
  obtain ⟨hgC, hgbw, Bg, hgB, hDgB⟩ := cube_presTransition_mark hφ hρ hρc hρ0 hρ1 hE hM hB hB0 ha x
    ℓ hT P₂ Bm hBm hν
  have hGi : ∀ s ∈ Icc (0 : ℝ) T, Integrable (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s) :=
    fun s hs => pathWeightedDens_integrable hW hψ hξ hζ ha hb hbpos m1.toIsLipSpaceField m2 ν
      hG₀m hM₀ hR'0 hR' d hT.le hVm hV0 hs (Ψ s) (fun ω y => (h1 s hs.1 ω).2 y) (h2 s hs.1)
  have hG0 : ∀ s y, 0 ≤ cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ s y := fun s y =>
    pathWeightedDens_nonneg P (preparedDensityPS_nonneg hf₀ hχ hp) _ _ _ _ _ _ _ y
  obtain ⟨Cm, hCm0, hCb⟩ := cube_majorant_bounds (ψ := ψ) (ξ := ξ) (ζ := ζ) (a := a) (b := b)
    (E := spaceMollify ρ E) (T := T) (d := d) (m0 := m0) (ν := ν) (k := k) (m := m) hψ hξ hζ ha hb
    hbpos hT hν hgC hgB hDgB
    (G := cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ) hGi hG0
  obtain ⟨⟨hH2', hHc', hHd'⟩, hJm', hCm', hS1', hS2', hS3'⟩ := cube_smooth_obligations_D k m hW hψ hφ
    hξ hζ ha hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp
    hlaw P₂ Bm hBm x ℓ d m0 hT Ψ h1 h2
  obtain ⟨Bw, BS, hB1, -, -, -⟩ := cubeExpMark_bounds hT hν hgC hgB hDgB d m0
  have hwg := isC12On_cubeExpMark (d := d) (m := m0) hT hgC
  obtain ⟨e₀, e₁, e₂, f₀', f₁, f₂, hreg⟩ := cube_smooth_regularity_concrete_all_D k m hW hψ hφ hξ hζ ha
    hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 ν hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN P₂ Bm hBm x ℓ d hT.le
    Bw (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2)
  obtain ⟨e₀', e₁', e₂', g₀', g₁', g₂', hreg'⟩ := cube_smooth_regularity_concrete_all_D k m hW hψ hφ hξ
    hζ ha hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 ν hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN P₂ Bm hBm x ℓ d
    hT.le Bw ⌈16 * (k : ℝ) * q⌉₊
  have hcl : ∀ r ∈ Icc (0 : ℝ) T, cubeHc k m T
      (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
      (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r =
      markedMarginal k m (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) r) := fun r hr => by
    funext Z; simp only [cubeHc, tclamp_eq hr]
  have hs1 : ∀ r ∈ Icc (0 : ℝ) T, (∀ Z, ‖cubeHc k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r Z‖ ≤ e₀) ∧
      (∀ Z, ‖fderiv ℝ (cubeHc k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r) Z‖ ≤ e₁) ∧
      (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2)) * ‖cubeHc k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r Zk‖ₑ ≤ ENNReal.ofReal f₀') ∧
      (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ (16 * k * ⌈q⌉₊ + 2 * (16 * k) + 2)) * ‖fderiv ℝ
        (cubeHc k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r) Zk‖ₑ ≤ ENNReal.ofReal f₁) := by
    intro r hr
    rw [hcl r hr]
    obtain ⟨⟨-, k1, k2, -⟩, k3, k4, -⟩ := hreg hr (Ψ r) (fun ω y => (h1 r hr.1 ω).2 y)
      (h2 r hr.1) (w := cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) r)
      (isC12On_continuous_slice hwg hr).measurable (fun z => hB1 r hr z)
    exact ⟨k1, k2, k3, k4⟩
  have hs2 : ∀ r ∈ Icc (0 : ℝ) T, (∀ Z, ‖cubeHc k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r Z‖ ≤ e₀') ∧
      (∫⁻ Zk, ENNReal.ofReal ((1 + ‖Zk‖) ^ ⌈16 * (k : ℝ) * q⌉₊) * ‖cubeHc k m T
        (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
        (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r Zk‖ₑ ≤ ENNReal.ofReal g₀') := by
    intro r hr
    rw [hcl r hr]
    obtain ⟨⟨-, k1, -, -⟩, k3, -, -⟩ := hreg' hr (Ψ r) (fun ω y => (h1 r hr.1 ω).2 y)
      (h2 r hr.1) (w := cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T) r)
      (isC12On_continuous_slice hwg hr).measurable (fun z => hB1 r hr z)
    exact ⟨k1, k3⟩
  have hH0 : ∀ r ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ cubeHc k m T
      (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
      (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) r Z := fun r hr Z =>
    markedMarginal_nonneg k m (hG0 _) (fun z => (Real.exp_pos _).le) Z
  obtain ⟨hGp, hGK, hGp0, -⟩ := zetaPotential_weight_hyp hψ hζ hζa
  obtain ⟨BK, -, hBK⟩ := exists_norm_kLoc_le hψ hζ ha
  obtain ⟨BG, hGB⟩ := exists_pairPot_le hψ hζ ha
  have hBG : 0 ≤ BG := (hGp0 0).trans (hGB 0)
  have hBK0 : 0 ≤ BK := (norm_nonneg _).trans (hBK 0)
  have hφL := contDiff_logWeight (N := k + m) (k := k) hGp hGp0
  obtain ⟨χe, Cχ, hCχ, hχe, hχec, hχe0, hχe1, hχeD, hχet⟩ :=
    exists_cutoff_family_fd (X := Fin k → Phase1)
  have hiu : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun z : Fin k → Phase1 =>
      (Real.exp (logWeight (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) z) *
        cubeHc k m T (cubeDensD P ψ φ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
          (cubeExpMark d m0 (cubeGpD P₂ Bm ν ρ E φ a x ℓ T)) t z) ^ q) := by
    intro t ht
    obtain ⟨Cr, -, hCr⟩ := integrable_retWeight_rpow (N := k + m) (k := k)
      (G := fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) hGp0 hGB
      hGp.continuous.measurable (CH := max e₀' 0) (le_max_right _ _) (s := q) (by linarith) 0
    have := (hCr (hH2' t).continuous.measurable (hH0 t ht)
      (fun Z => ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (hs2 t ht).1 Z)).trans
        (le_max_left _ _)) (c := max g₀' 0) (le_max_right _ _)
      ((hs2 t ht).2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))).1
    simpa [exp_logWeight hGp0] using this
  obtain ⟨hED, hI1, hI2, hI3, hI4⟩ := cubeExh_of_data (N := k + m) (ν := ν) (ψ := ψ) (ζ := ζ)
    (a := a) (E := spaceMollify ρ E) (ME := M) (K := BK) hψ hζ ha m1.continuous m2
    hBK hν hT.le hq (n := 16 * k)
    (A := (2 + 2 * k * BG) ^ (8 * k)) (L := 32 * k + 32 * (k : ℝ) ^ 2 * BK) (M := 48 * k)
    (c0 := e₀) (c1 := e₁) (dH := max f₀' 0) (dD := max f₁ 0) (Cm := Cm)
    (by positivity) (by positivity) (by positivity) hCm0 (le_max_right _ _) (le_max_right _ _)
    hφL (fun Z => by rw [exp_logWeight hGp0]; exact retWeight_le_poly hGp0 hGB Z)
    (norm_fderiv_logWeight_le_lin hGp hGK hGp0 hBK) (abs_velLap_logWeight_le hGp hGK hGp0)
    hH2' hHc' hHd' (fun r hr => hH0 r hr) (fun r hr => (hs1 r hr).1) (fun r hr => (hs1 r hr).2.1)
    (fun r hr => (hs1 r hr).2.2.1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    (fun r hr => (hs1 r hr).2.2.2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    hJm' hCm' hS1' hS2' hS3' (fun r hr => hCb r hr) hiu hχe hχec hχe0 hχe1 hχet hCχ hχeD
  exact ⟨χe, hχe, hχec, hχe0, hED, hI1, hI2, hI3, hI4⟩

end TerminalFieldCoulomb.Cube
