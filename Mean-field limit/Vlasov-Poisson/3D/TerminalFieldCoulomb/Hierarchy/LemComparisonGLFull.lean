import Mathlib
import TerminalFieldCoulomb.Hierarchy.LemComparisonGLHorizon

/-!
# lem:comparison at `G_L` on the closed horizon `0 ≤ t ≤ T` (`lem_comparison`; A68;
the corresponding source passage, the corresponding source passage, the corresponding source passage)

`lem_comparison_GL_horizon` assumes `0 < t`; the source allows `t = 0` (the corresponding source passage "`0 ≤ s ≤ t ≤ T`";
the the corresponding source passage mesh contains `t = 0`). `lem_comparison_GL_full` has the same statement and the same
constants (`B_* = barB C₀ (barrierConstGL M_E B) T`, `C_* = C(B_* + B_*²)`, `C₀` from
`levelNormQ_prepared_init_le_GL_unif`) with `0 ≤ t ≤ T`. For `t > 0` it is
`lem_comparison_barrier_GL_horizon_of`; for `t = 0` only `s = 0` occurs, the density is the
prepared law (`auxDens_zero`), and the the corresponding source passage initial bound `2 C₀^k e^{16R}` is at most the barrier
since `C₀ ≤ barB C₀ C 0 ≤ barB C₀ C T` and `∫₀⁰ = 0`.
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- **lem:comparison at `G_L`, closed horizon `0 ≤ t ≤ T`** (the corresponding source passage, the corresponding source passage; DEPGRAPH contract
`tfc.src.lem_comparison`; A68). Identical to `lem_comparison_GL_horizon` except that the barrier
branch allows `t = 0`; `B_*, C_*` depend only on `f₀, L, T, M_E` and the mark bound `B ≥ 1`. -/
theorem lem_comparison_GL_full {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    (hf₀2 : ContDiff ℝ 2 f₀) {L : ℝ} (hL : 0 ≤ L) {T : ℝ} (hT : 0 < T) (ME : ℝ) {B : ℝ}
    (hB : 1 ≤ B) :
    ∃ Bs Cs : ℝ, 0 < Bs ∧ 0 ≤ Cs ∧
    (∀ (q ν a Abar : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 / ν N) atTop (𝓝 0) →
      Tendsto (fun N => Comparison.kappa (a N) (q N) * Abar N) atTop (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_hζ : 0 < ζ) (_hζa : ζ < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME)
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
        (_hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
        (_hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        (_hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
        {η χ : ℝ → ℝ} {R p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 0 < R) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Y)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T)
        {w : ℝ → Phase1 → ℝ} (_hw : HRS.IsC12On t univ w) (_hbw : IsBackwardSol t (ν N) E w)
        (_hw0 : ∀ s ∈ Icc 0 t, ∀ z, 0 ≤ w s z) (_hwB : ∀ s ∈ Icc 0 t, ∀ z, |w s z| ≤ B)
        {Bd : ℝ} (_hDwB : ∀ s ∈ Icc 0 t, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ Bd)
        (_hwint : Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w 0 z))
        (_hwnorm : ∫ z : Phase1, f₀ (toPhaseL z) * w 0 z = 1)
        (_hA : ∀ s ∈ Icc 0 t, velSupA1 (w s) ≤ Abar N),
      ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y t) = y) ∧
        ((∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k ≤ N, ∀ s ∈ Icc 0 t,
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x) (q N)
              (auxDens P (preparedDensityPS χ η R p f₀) Ψ s) (w s) k ^ (1 / q N) ≤
            2 * Real.exp (16 * R) * Bs ^ k *
              Real.exp (Cs * N * ∫ u in (0 : ℝ)..s,
                velLpD (q N / (q N - 1)) (w u) * (Comparison.kappa (a N) (q N) + b u)))) ∧
    (∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_hζ : 0 < ζ) (_hζa : ζ < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME)
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
        (_hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
        (_hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        (_hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 0 < Rs N) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Y)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (Rs N) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y t) = y) ∧
        ((∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t,
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x) (q N)
              (auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s) (fun _ => (1 : ℝ)) k ^ (1 / q N) ≤
            2 * Bs ^ k * ordWeight (Rs N) k)) := by
  obtain ⟨C0, hC0, hinit⟩ := levelNormQ_prepared_init_le_GL_unif hf₀ hL
  have hC := barrierConstGL_nonneg ME B
  have hBs := barB_pos C0 (barrierConstGL ME B) T
  refine ⟨barB C0 (barrierConstGL ME B) T, barrierConstGL ME B * (barB C0 (barrierConstGL ME B) T +
    barB C0 (barrierConstGL ME B) T ^ 2), hBs, by positivity, ?_,
    lem_comparison_ordinary_GL_eventually_of hf₀ hf₀2 hL hT ME hB hC0 hinit⟩
  intro q ν a Abar hq hν h1 h2
  obtain ⟨N0, hN0⟩ := lem_comparison_barrier_GL_horizon_of hf₀ hf₀2 hL ME B hC0 hinit
    q ν a Abar hq hν h1 h2
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hq
  refine ⟨max N0 N1, fun N hN hN1' Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb hbpos DE hE
    hEM D2E hE2 hD2Ec BE₁ BE₂ hBE₁ hBE₂ η χ R p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT w hw
    hbw hw0 hwB Bd hDwB hwint hwnorm hA => ?_⟩
  rcases ht.lt_or_eq with ht' | rfl
  · exact hN0 N (le_of_max_le_left hN) hN1' P ℱ hW' hae hψ hξ hζ hζa hb hbpos hE hEM hE2 hD2Ec
      hBE₁ hBE₂ hη hη2 hχ hχ2 hR hp hY₀ hY hlaw ht' htT hw hbw hw0 hwB hDwB hwint hwnorm hA
  · have ha : 0 < a N := hζ.trans hζa
    have hbL := isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField N
    have hex : ∀ t, 0 ≤ t → ∀ ω, ∃ Φ : PS N ≃ₜ PS N, ∀ y, Φ (HRS.picardLim
        (zetaAuxDrift ψ ξ ζ (a N) b E N) (noiseVec N (ν N)) (fun s => W' s ω) y t) = y := by
      intro t ht ω
      obtain ⟨Φ, -, h1, -⟩ := zetaAuxPath_transported_density hψ hξ hζ ha hb hbpos hE N
        (ν := ν N) (hW'.cont ω) (Y := fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y)
        (fun y => HRS.isPathSolution_picardLim _ hbL _ (hW'.cont ω) (hW'.zero ω) y) ht
      exact ⟨Φ, h1⟩
    classical
    let Ψ : ℝ → Ω → PS N ≃ₜ PS N := fun t ω =>
      if ht : 0 ≤ t then (hex t ht ω).choose else Homeomorph.refl _
    have hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
        (noiseVec N (ν N)) (fun s => W' s ω) y t) = y := fun t ht ω y => by
      simp only [Ψ, ht, ↓reduceDIte]; exact (hex t ht ω).choose_spec y
    refine ⟨Ψ, hΨ, fun _ k hk s hs => ?_⟩
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
    rw [auxDens_zero hW' hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField hΨ]
    have hq1 : 1 ≤ q N := by linarith [hN1 N (le_of_max_le_right hN)]
    refine ((hinit (q N) hq1 ψ ζ (a N) hψ hζ hζa η χ R p N (w 0) hη hχ hR hN1' hp
      (isC12On_continuous_slice hw h0).measurable (hw0 0 h0) hwint hwnorm k hk).1).trans ?_
    have hCB : C0 ≤ barB C0 (barrierConstGL ME B) T :=
      (le_barB_zero C0 _).trans (barB_mono hC hT.le)
    have hpow : C0 ^ k ≤ barB C0 (barrierConstGL ME B) T ^ k := pow_le_pow_left₀ hC0 hCB k
    simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one]
    nlinarith [Real.exp_pos (16 * R)]

end TerminalFieldCoulomb.Hierarchy
