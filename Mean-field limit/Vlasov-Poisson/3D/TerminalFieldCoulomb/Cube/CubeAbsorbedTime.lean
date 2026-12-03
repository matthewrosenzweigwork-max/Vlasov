import Mathlib
import TerminalFieldCoulomb.Cube.CubeAbsorbedLevel
import TerminalFieldCoulomb.Cube.CubeLevelWeightInt
import TerminalFieldCoulomb.Cube.CubeDensRegular
import TerminalFieldCoulomb.Cube.CubeLevelRep
import TerminalFieldCoulomb.Cube.CubeMarkVel

/-!
# The absorbed cube `L^q` data at one time for the concrete system (5c item i7, glue; the corresponding source passage--the corresponding source passage)

`cube_absorbed_data_time`: at one time `u ∈ [0,T]` and one level `(k, m)` of ONE `(k+m)`-particle cube
system (any inverse-flow family `Ψ`), the time integrand `g_k(u) = q · lqRHS(…)` of
`cube_level_representation` satisfies `CubeAbsorbedData` with the coefficients identified by the
abstract mark estimates `hs1`--`hs4` (`C_w`, `A₁`, `D`, `G_v`, `D_S`; discharged separately by
`cube_mark_estimates`).  The regularity and integrability hypotheses of `cube_absorbed_data_level`
are discharged from `cube_GL_smooth_integrability_all`, `cube_levelWeight_rpow_integrable` and
`cube_dens_regular`; the weight-calculus bounds `hβ`, `hcp` from `weightBracket_le`,
`sum_norm_sq_velGrad_logWeight_le` with `M_E = M` (the mollification does not increase the bound).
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
/-- **`CubeAbsorbedData` at one time and level for the concrete cube system** (the corresponding source passage--the corresponding source passage): see the
module docstring. -/
theorem cube_absorbed_data_time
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
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hg : HRS.IsC12On T univ (cubeGp P₂ Bm ν ρ E ψ a x ℓ T))
    {Cw A1 D Gv DS C ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hw : ∀ z, |cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u z| ≤ Cw)
    (hDw : ∀ z, velDerivNorm (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u) z ≤ A1)
    (hD : ∫⁻ z : Phase, ‖velGradVec (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u)
      (WithLp.ofLp z)‖ₑ ^ pp * ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal D ^ pp)
    (hD0 : 0 ≤ D) (hGv0 : 0 ≤ Gv)
    (hGv : ∀ (z : Phase1) (c : Space),
      |fderiv ℝ (cubeGp P₂ Bm ν ρ E ψ a x ℓ T u) z ((0 : Space), c)| ≤ Gv * ‖c‖)
    (hSm : Measurable (cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u))
    (hS0 : ∀ z, 0 ≤ cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u z)
    (hDS : ∫⁻ z : Phase, ‖cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u (WithLp.ofLp z)‖ₑ ^ pp *
      ENNReal.ofReal (Comparison.sigmaW z) ≤ ENNReal.ofReal DS ^ pp) (hDS0 : 0 ≤ DS)
    (hqb : q * b u ^ 2 ≤ ν)
    (hMpos : 0 < levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u) k ^ (1 / q))
    (hCC : (8 * (2 + M ^ 2) + 104) + 4 + (Comparison.fluxConst * Cw) ^ 2 ≤ C)
    (hs1 : Comparison.fluxConst * Comparison.kappa a q * A1 ≤ C * ε₁)
    (hs3 : 2 * |d| * b u * Gv ≤ C * ε₂)
    (hs2 : Comparison.fluxConst * Cw * Comparison.kappa a q * D ≤ δ₁) (hs4 : DS ≤ δ₂) :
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
      (_hφdef : φ = logWeight (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x)),
      CubeAbsorbedData k (k + m) q ν (Comparison.kappa a q) C ε₁ ε₂ δ₁ δ₂
        (q * lqRHS volume ν q (expWt φ (H u)) (fun i x => velSlot (fderiv ℝ (expWt φ (H u)) x) i) (fun i x => velSlot (fderiv ℝ φ x) i) (fun i x => Real.exp (φ x) • Jc u x i) (fun i x => Real.exp (φ x) • Cc u x i) (fun x => fderiv ℝ φ x (retField ψ ζ a (k + m) (spaceMollify ρ E) u x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φ Z) * S1 u Z)
          (fun Z => Real.exp (φ Z) * S2 u Z) (fun Z => Real.exp (φ Z) * S3 u Z))
        (levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u) k ^ (1 / q))
        (levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u) (k + 1) ^ (1 / q))
        (levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u) (k + 2) ^ (1 / q)) := by
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def φ hφdef
  have hq2 : 2 ≤ q := by linarith
  obtain ⟨hGp2, hGK, hGp0, hodd⟩ := zetaPotential_weight_hyp hψ hζ hζa
  set Gp := fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x with hGpdef
  have hGpm : Measurable Gp := hGp2.continuous.measurable
  obtain ⟨hGm, hGi, hG0⟩ := cube_dens_regular k m hW hψ hξ hζ ha hζa hb hbpos hρ hρc hρ0 hρ1 hE hM
    hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm x ℓ d m0 hT hΨ hu
  obtain ⟨m1, hMm, -⟩ := spaceMollify_isC3 hρ hρc hρ0 hρ1 hE hM hB
  have hgc := isC12On_continuous_slice hg hu
  have hDg := isC12On_continuous_fderiv_slice hg hu
  have hwc : Continuous (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u) := by
    unfold cubeExpMark
    exact Real.continuous_exp.comp (continuous_const.mul (hgc.sub continuous_const))
  have hLW : ∀ j m' (h' : j + m' = k + m), Integrable fun Z : Fin j → Phase1 =>
      ‖retWeight (k + m) Gp Z * markedMarginalCast j m' h'
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u) Z‖ ^ q := fun j m' h' =>
    cube_levelWeight_rpow_integrable hW hψ hξ hζ ha hζa hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν
      hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm x ℓ d m0 hT hΨ hq2 j m' h' hu
  obtain ⟨χe, -, -, -, hED, hI1, hI2, hI3, hI4⟩ := cube_GL_smooth_integrability_all k m hW hψ hξ
    hζ ha hζa hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp
    hlaw P₂ Bm hBm x ℓ d m0 hT hΨ hHdef hJdef hCdef hS1def hS2def hS3def hφdef hq2
  subst hHdef hJdef hCdef hS1def hS2def hS3def hφdef
  have hI1 := hI1 u hu
  have hI2 := hI2 u hu
  have hI3 := hI3 u hu
  have hI4 := hI4 u hu
  have hee : ∀ Z : Fin k → Phase1, Real.exp (logWeight (k + m) Gp Z) = retWeight (k + m) Gp Z :=
    fun Z => exp_logWeight hGp0 Z
  have hFe : expWt (logWeight (k + m) Gp) (cubeHc k m T
      (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ)
      (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) u) = fun Z => retWeight (k + m) Gp Z *
      markedMarginal k m (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u) Z :=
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
      (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ u)
      (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) u) Z‖ ^ q := by
    simpa only [markedMarginalCast, castPS_rfl] using hLW k m rfl
  exact cube_absorbed_data_level hψ hξ hζ hζa hb hbpos m1.continuous hGp0 hGpm hpq hq hν0 hν1 hGm
    hGi hG0 hwc (fun z => (Real.exp_pos _).le) hw hDw hD hD0 u (d := d)
    (g := cubeGp P₂ Bm ν ρ E ψ a x ℓ T) hDg hGv0 hGv hSm hS0 hDS hDS0 hqb hMk hMpos
    (fun m' h => hLW (k + 1) m' h) (fun m' h => hLW (k + 2) m' h) hβ hcp hI1 hI2 hI3 hI4 hCC hs1
    hs3 hs2 hs4

end TerminalFieldCoulomb.Cube
