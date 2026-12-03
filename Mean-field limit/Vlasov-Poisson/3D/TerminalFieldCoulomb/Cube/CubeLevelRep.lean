import Mathlib
import TerminalFieldCoulomb.Cube.CubePsiUnique
import TerminalFieldCoulomb.Cube.CubeLevelNormAll

/-!
# Per-level integrated representation and continuity of the cube level norms (5c item ii2)

`cube_level_representation`: for ONE `N`-particle cube system (smooth data, `0 < ζ < a`, any
inverse-flow family `Ψ`), at every level `k` (`k + m = N`, the level-`k` data read through
`castPS`), with `N_k(t) = levelNormQ N G_L q (F_N(t)) (w(t)) k` (`= ‖P_k H_k(t)‖_q^q`) and the time
integrand `g_k(r) = q · lqRHS(…)` of `cube_lq_integrated_identity_GL_smooth`:

* `g_k` is interval integrable on `[0,T]`;
* `t ↦ N_k(t)` is continuous on `[0,T]`;
* `N_k(t) = N_k(0) + ∫_0^t g_k` for `t ∈ [0,T]`.

Inputs: `cube_lq_integrated_identity_GL_smooth_all`, `cube_GL_smooth_integrability_all` (the
`ExhaustionData` bound `bound_a` gives integrability of `r ↦ ∫ a′(r) = g_k(r)`), and
`cube_levelNormQ_eq_all`.
-/


namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **ii2: per-level integrated representation and continuity** (the corresponding source passage): see the module
docstring. -/
theorem cube_level_representation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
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
      (noiseVec N ν) (fun r => W r ω) y s) = y) :
    ∀ {H : ℝ → (Fin k → Phase1) → ℝ} {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space}
      {S1 S2 S3 : ℝ → (Fin k → Phase1) → ℝ}
      (_hHdef : H = cubeHc k m T (fun r z => cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hJdef : Jc = cubeJc ψ ζ a k m T (fun r z => cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hCdef : Cc = cubeCc ψ ξ a b (spaceMollify ρ E) k m T (fun r z => cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hS1def : S1 = cubeS1c ψ ζ a k m T (fun r z => cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hS2def : S2 = cubeS2c ψ ζ a k m T (fun r z => cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
      (_hS3def : S3 = cubeS3c ψ ξ a b (spaceMollify ρ E) d (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) k m T
        (fun r z => cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ r (castPS hkm z)) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)) (cubeExpSrc ν d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T)))
    {φ : (Fin k → Phase1) → ℝ}
    (_hφdef : φ = logWeight N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x))
    {q : ℝ} (_hq : 2 ≤ q),
    IntervalIntegrable (fun r => q * lqRHS volume ν q (expWt φ (H r)) (fun i x => velSlot (fderiv ℝ (expWt φ (H r)) x) i) (fun i x => velSlot (fderiv ℝ φ x) i) (fun i x => Real.exp (φ x) • Jc r x i) (fun i x => Real.exp (φ x) • Cc r x i) (fun x => fderiv ℝ φ x (retField ψ ζ a N (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φ Z) * S1 r Z)
          (fun Z => Real.exp (φ Z) * S2 r Z) (fun Z => Real.exp (φ Z) * S3 r Z)) volume 0 T ∧
    ContinuousOn (fun t => levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ t) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) t) k) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ t) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) t) k =
      levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ 0) (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) 0) k + ∫ r in (0 : ℝ)..t, q * lqRHS volume ν q (expWt φ (H r)) (fun i x => velSlot (fderiv ℝ (expWt φ (H r)) x) i) (fun i x => velSlot (fderiv ℝ φ x) i) (fun i x => Real.exp (φ x) • Jc r x i) (fun i x => Real.exp (φ x) • Cc r x i) (fun x => fderiv ℝ φ x (retField ψ ζ a N (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φ Z) * S1 r Z)
          (fun Z => Real.exp (φ Z) * S2 r Z) (fun Z => Real.exp (φ Z) * S3 r Z) := by
  intro H Jc Cc S1 S2 S3 hHdef hJdef hCdef hS1def hS2def hS3def φ hφdef q hq
  have hlev := cube_levelNormQ_eq_all P hψ ξ hζ hζa b ρ E ν hf₀ hχ hp P₂ Bm x ℓ d m0 T W Ψ
    (η := η) (R := R) (q := q) k m hkm
  subst hkm
  have hid := cube_lq_integrated_identity_GL_smooth_all k m hW hψ hξ hζ ha hζa hb
    hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp hlaw P₂ Bm hBm
    x ℓ d m0 hT hΨ hHdef hJdef hCdef hS1def hS2def hS3def hφdef hq
  obtain ⟨χe, -, -, -, hED, hI1, hI2, hI3, hI4⟩ := cube_GL_smooth_integrability_all k m hW hψ hξ
    hζ ha hζa hb hbpos hρ hρc hρ0 hρ1 hE hM hB hB0 hν hY₀ hY hf₀ hf₀2 hη hη2 hL hχ hχ2 hR hN hp
    hlaw P₂ Bm hBm x ℓ d m0 hT hΨ hHdef hJdef hCdef hS1def hS2def hS3def hφdef hq
  have hH0 : ∀ r ∈ Icc (0 : ℝ) T, ∀ Z, 0 ≤ H r Z := fun r _ Z => by
    rw [hHdef]
    exact markedMarginal_nonneg k m
      (fun y => pathWeightedDens_nonneg P (preparedDensityPS_nonneg hf₀ hχ hp) _ _ _ _ _ _ _ y)
      (fun z => (Real.exp_pos _).le) Z
  have hNk : ∀ t ∈ Icc (0 : ℝ) T,
      levelNormQ (k + m) (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ a x) q
        (cubeDens P ψ ξ ζ a b ρ E ν χ η R p f₀ P₂ Bm x ℓ d T W Ψ t)
        (cubeExpMark d m0 (cubeGp P₂ Bm ν ρ E ψ a x ℓ T) t) k =
      ∫ x, (Real.exp (φ x) * H t x) ^ q := fun t ht => by
    rw [← hlev t ht, hHdef, hφdef]
  -- the time integrand agrees with `∫ a′` on `[0,T]`
  have hga : ∀ r ∈ Icc (0 : ℝ) T,
      ∫ x, lqA' ν φ (H r) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z)
        (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
        (fun x => (q - 2) * x ^ q) x =
      q * lqRHS volume ν q (expWt φ (H r)) (fun i x => velSlot (fderiv ℝ (expWt φ (H r)) x) i) (fun i x => velSlot (fderiv ℝ φ x) i) (fun i x => Real.exp (φ x) • Jc r x i) (fun i x => Real.exp (φ x) • Cc r x i) (fun x => fderiv ℝ φ x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
          ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φ Z) * S1 r Z)
          (fun Z => Real.exp (φ Z) * S2 r Z) (fun Z => Real.exp (φ Z) * S3 r Z) := by
    intro r hr
    have hpt : ∀ x, lqA' ν φ (H r) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
          (fun Z => S1 r Z + S2 r Z + S3 r Z)
          (fun x => q * x ^ (q - 1)) (fun x => q * (q - 1) * x ^ (q - 2))
          (fun x => (q - 2) * x ^ q) x =
        q * lqRHSDens ν q (expWt φ (H r)) (fun i x => velSlot (fderiv ℝ (expWt φ (H r)) x) i) (fun i x => velSlot (fderiv ℝ φ x) i) (fun i x => Real.exp (φ x) • Jc r x i) (fun i x => Real.exp (φ x) • Cc r x i) (fun x => fderiv ℝ φ x (retField ψ ζ a (k + m) (spaceMollify ρ E) r x) + ν * ∑ i, ‖velSlot (fderiv ℝ φ x) i‖ ^ 2 -
            ν * (1 - 2 / q) * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) x (velBasis i c) (velBasis i c)) (fun Z => Real.exp (φ Z) * S1 r Z)
            (fun Z => Real.exp (φ Z) * S2 r Z) (fun Z => Real.exp (φ Z) * S3 r Z) x := fun x =>
      lqA'_eq_q_lqRHSDens hq φ (H r) (retField ψ ζ a (k + m) (spaceMollify ρ E) r) (Jc r) (Cc r)
        (fun Z => S1 r Z + S2 r Z + S3 r Z) (fun Z => Real.exp (φ Z) * S1 r Z)
        (fun Z => Real.exp (φ Z) * S2 r Z) (fun Z => Real.exp (φ Z) * S3 r Z) x
        (mul_nonneg (Real.exp_pos _).le (hH0 r hr x)) (by ring)
    simp only [hpt]
    exact integral_q_lqRHSDens (hI1 r hr) (hI2 r hr) (hI3 r hr) (hI4 r hr)
  -- integrability of `r ↦ ∫ a′(r)` on `[0,T]` from `ExhaustionData`
  have := isAddHaar_volume_markCarrier k
  obtain ⟨K, hK⟩ := hED.bound_a
  have hgm := measurable_integral_param (μ := (volume : Measure (Fin k → Phase1))) hED.meas_a
  have hgI : IntegrableOn (fun r => ∫ x, lqA' ν φ (H r) (retField ψ ζ a (k + m)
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
    have hc := (continuousOn_const (c := ∫ x, (Real.exp (φ x) * H 0 x) ^ q)
      (s := Icc (0 : ℝ) T)).add hprim
    refine hc.congr fun t ht => ?_
    rw [hNk t ht, hid t ht]
    rfl
  · rw [hNk t ht, hid t ht, hNk 0 ⟨le_rfl, hT.le⟩]

end TerminalFieldCoulomb.Cube
