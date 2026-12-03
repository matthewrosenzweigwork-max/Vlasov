import Mathlib
import TerminalFieldCoulomb.Hierarchy.LemComparisonGL

/-!
# lem:comparison at `G_L` with eventual parameter bounds (`lem_comparison`; the corresponding source passage)

* `lem_comparison_GL_eventually`: `lem_comparison_GL` with `q_N ≥ 4` and `0 < ν_N ≤ 1` assumed
  only for all large `N` (`∀ᶠ N in atTop`). Derived from `lem_comparison_GL` by replacing the
  finitely many early terms of `q, ν` by `4, 1`; the constants `B_*, C_*` are the same.
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

/-- **lem:comparison at `G_L`, eventual parameter bounds** (the corresponding source passage; DEPGRAPH contract
`tfc.src.lem_comparison`): `lem_comparison_GL` with `∀ᶠ N, 4 ≤ q_N` and `∀ᶠ N, 0 < ν_N ≤ 1` in
place of the bounds for every `N`; the same `B_*, C_*` (depending on `f₀, L, T, M_E, B` only). -/
theorem lem_comparison_GL_eventually {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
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
        {w : ℝ → Phase1 → ℝ} (_hw : HRS.IsC12On T univ w) (_hbw : IsBackwardSol T (ν N) E w)
        (_hw0 : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ w s z) (_hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B)
        {Bd : ℝ} (_hDwB : ∀ s ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (w s) z‖ ≤ Bd)
        (_hwint : Integrable (fun z : Phase1 => f₀ (toPhaseL z) * w 0 z))
        (_hwnorm : ∫ z : Phase1, f₀ (toPhaseL z) * w 0 z = 1)
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T) (_hA : ∀ s ∈ Icc 0 t, velSupA1 (w s) ≤ Abar N),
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
  obtain ⟨Bs, Cs, hBs, hCs, h1, h2⟩ := lem_comparison_GL hf₀ hf₀2 hL hT ME hB
  refine ⟨Bs, Cs, hBs, hCs, ?_, ?_⟩
  · intro q ν a Abar hq hν hκ hA
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hq.and hν)
    set q' : ℕ → ℝ := fun N => if N1 ≤ N then q N else 4 with hq'd
    set ν' : ℕ → ℝ := fun N => if N1 ≤ N then ν N else 1 with hν'd
    have hq' : ∀ N, 4 ≤ q' N := fun N => by
      simp only [hq'd]; split_ifs with h
      · exact (hN1 N h).1
      · exact le_rfl
    have hν' : ∀ N, 0 < ν' N ∧ ν' N ≤ 1 := fun N => by
      simp only [hν'd]; split_ifs with h
      · exact (hN1 N h).2
      · exact ⟨one_pos, le_rfl⟩
    have hev : (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 / ν N) =ᶠ[atTop]
        fun N => q' N * Comparison.kappa (a N) (q' N) ^ 2 / ν' N := by
      filter_upwards [eventually_ge_atTop N1] with N hN
      simp only [hq'd, hν'd, hN, ↓reduceIte]
    have hevA : (fun N => Comparison.kappa (a N) (q N) * Abar N) =ᶠ[atTop]
        fun N => Comparison.kappa (a N) (q' N) * Abar N := by
      filter_upwards [eventually_ge_atTop N1] with N hN
      simp only [hq'd, hN, ↓reduceIte]
    obtain ⟨N0, hmain⟩ := h1 q' ν' a Abar hq' hν' (hκ.congr' hev) (hA.congr' hevA)
    refine ⟨max N0 N1, fun N hN hN1' => ?_⟩
    have hN1N : N1 ≤ N := le_of_max_le_right hN
    have e1 : q' N = q N := by simp only [hq'd, hN1N, ↓reduceIte]
    have e2 : ν' N = ν N := by simp only [hν'd, hN1N, ↓reduceIte]
    rw [← e1, ← e2]
    intro Ω mΩ
    exact hmain N (le_of_max_le_left hN) hN1' (Ω := Ω) (mΩ := mΩ)
  · intro q ν a Rs hq hν hκ
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hq.and hν)
    set q' : ℕ → ℝ := fun N => if N1 ≤ N then q N else 4 with hq'd
    set ν' : ℕ → ℝ := fun N => if N1 ≤ N then ν N else 1 with hν'd
    have hq' : ∀ N, 4 ≤ q' N := fun N => by
      simp only [hq'd]; split_ifs with h
      · exact (hN1 N h).1
      · exact le_rfl
    have hν' : ∀ N, 0 < ν' N ∧ ν' N ≤ 1 := fun N => by
      simp only [hν'd]; split_ifs with h
      · exact (hN1 N h).2
      · exact ⟨one_pos, le_rfl⟩
    have hev : (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N)
        =ᶠ[atTop] fun N => q' N * Comparison.kappa (a N) (q' N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν' N := by
      filter_upwards [eventually_ge_atTop N1] with N hN
      simp only [hq'd, hν'd, hN, ↓reduceIte]
    obtain ⟨N0, hmain⟩ := h2 q' ν' a Rs hq' hν' (hκ.congr' hev)
    refine ⟨max N0 N1, fun N hN hN1' => ?_⟩
    have hN1N : N1 ≤ N := le_of_max_le_right hN
    have e1 : q' N = q N := by simp only [hq'd, hN1N, ↓reduceIte]
    have e2 : ν' N = ν N := by simp only [hν'd, hN1N, ↓reduceIte]
    rw [← e1, ← e2]
    intro Ω mΩ
    exact hmain N (le_of_max_le_left hN) hN1' (Ω := Ω) (mΩ := mΩ)

end TerminalFieldCoulomb.Hierarchy
