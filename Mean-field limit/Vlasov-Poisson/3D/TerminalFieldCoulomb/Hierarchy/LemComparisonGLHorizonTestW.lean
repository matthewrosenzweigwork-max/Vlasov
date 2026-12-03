import Mathlib
import TerminalFieldCoulomb.Hierarchy.LemComparisonGLHorizon
import TerminalFieldCoulomb.Hierarchy.TestWVelSup

/-!
# Composition check: lem:comparison on `[0, t]` with the prescribed test mark (A64 item 2;
the corresponding source passage, the corresponding source passage, the corresponding source passage)

`lem_comparison_GL_horizon_testW` instantiates the eq:barrier branch of
`lem_comparison_GL_horizon` with `w(s) = testW … t s ∘ toPhaseL` (the corresponding source passage): `HRS.IsC12On t`,
`IsBackwardSol t` and `‖Dw‖ ≤ K` from `testW_mark_backward`, `0 ≤ w ≤ C_w` from
`pres_w_estimates` (the mark bound `B := C_w ≥ 1` depends on `T, f₀, φ, M_E, B_E` only),
`∫ f₀ w(0) = 1` from `testW_init_normalized`, and `A₁(s) ≤ C_A |d| t / a³ ≤ C_A |d| T / a³ =: Ā_N`
from `testW_velSupA1_le`. The test mollifier `φ` and the field-derivative bound `B_E` are fixed
before `B_*, C_*, C_A`.
-/

namespace TerminalFieldCoulomb.Hierarchy
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed

universe u

/-- **eq:barrier for the prescribed test mark on `[0, t]`** (A64 item 2): `∃ B_* C_* C_A`
(depending on `f₀, L, T, M_E, B_E, φ`), then under `q κ²/ν = o(1)` and `κ C_A |d| T / a³ = o(1)`,
for large `N`, for every system with `‖DE‖ ≤ B_E`, `0 < t ≤ T`, `a_N < 1`, `|d_N|/a_N² ≤ 1` and
any Brownian `(Ω', P', B_m)` defining `testW`, eq:barrier holds on `[0, t]` under `q b² ≤ ν`. -/
theorem lem_comparison_GL_horizon_testW {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    (hf₀2 : ContDiff ℝ 2 f₀) {L : ℝ} (hL : 0 ≤ L) {T : ℝ} (hT : 0 < T) (ME BE : ℝ)
    (hBE : 0 ≤ BE) {φ : Space → ℝ} (hφ : IsRadialMollifier φ) :
    ∃ Bs Cs CA : ℝ, 0 < Bs ∧ 0 ≤ Cs ∧ 1 ≤ CA ∧
    ∀ (q ν a d : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 / ν N) atTop (𝓝 0) →
      Tendsto (fun N => Comparison.kappa (a N) (q N) * (CA * |d N| * T * (a N ^ 3)⁻¹)) atTop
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
        (_hD2Ec : Continuous (uncurry D2E)) {BE₂ : ℝ} (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE)
        (_hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂)
        {η χ : ℝ → ℝ} {R p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 0 < R) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Y)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y))
        {t : ℝ} (_ht : 0 < t) (_htT : t ≤ T) (_ha1 : a N < 1) (x : Space) (ℓ : Fin 3)
        (_hd : |d N| * (a N ^ 2)⁻¹ ≤ 1)
        {Ω' : Type u} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Bm : ℝ≥0 → Ω' → Space) (_hBm : IsBrownian3 P' Bm),
      ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y t) = y) ∧
        ((∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k ≤ N, ∀ s ∈ Icc 0 t,
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x) (q N)
              (auxDens P (preparedDensityPS χ η R p f₀) Ψ s)
              (fun z => testW P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t s (toPhaseL z)) k ^ (1 / q N) ≤
            2 * Real.exp (16 * R) * Bs ^ k *
              Real.exp (Cs * N * ∫ u in (0 : ℝ)..s,
                velLpD (q N / (q N - 1))
                  (fun z => testW P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t u (toPhaseL z)) *
                  (Comparison.kappa (a N) (q N) + b u))) := by
  obtain ⟨Cw, hCw1, hCw⟩ := pres_w_estimates.{u} hT.le hf₀ hφ ME BE hBE
  obtain ⟨CA, hCA1, hCA⟩ := testW_velSupA1_le.{u} hT.le hf₀ hφ ME BE hBE
  obtain ⟨CI, -, hCI⟩ := testW_init_normalized.{u} hT.le hf₀ hφ ME BE hBE
  obtain ⟨Bs, Cs, hBs, hCs, hbar, -⟩ := lem_comparison_GL_horizon.{_, 0} hf₀ hf₀2 hL hT ME hCw1
  refine ⟨Bs, Cs, CA, hBs, hCs, hCA1, ?_⟩
  intro q ν a d hq hν h1 h2
  obtain ⟨N0, hN0⟩ := hbar q ν a (fun N => CA * |d N| * T * (a N ^ 3)⁻¹) hq hν h1 h2
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hν
  refine ⟨max N0 N1, ?_⟩
  intro N hN hN1' Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb hbpos DE hE hEM D2E hE2
    hD2Ec BE₂ hBE₁ hBE₂ η χ R p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT ha1 x ℓ hd Ω' _
    P' _ Bm hBm
  have hνN := hN1 N (le_of_max_le_right hN)
  have hνI : ν N ∈ Icc (0 : ℝ) 1 := ⟨hνN.1.le, hνN.2⟩
  have ha : 0 < a N := hζ.trans hζa
  have htI : t ∈ Icc 0 T := ⟨ht.le, htT⟩
  have htI' : t ∈ Ioc 0 T := ⟨ht, htT⟩
  obtain ⟨hw12, hbw, K, hK⟩ := testW_mark_backward hφ hBE ha x ℓ (d N) ht P' Bm hBm hνN.1.le hE
    hE2 hD2Ec hEM hBE₁ hBE₂ f₀
  have hwb := fun s hs => (hCw P' Bm hBm (ν N) hνI E DE hE hEM hBE₁ (a N) ha ha1 t htI x ℓ (d N)
    hd s hs).1
  have hA := hCA P' Bm hBm (ν N) hνI E DE D2E BE₂ hE hE2 hD2Ec hEM hBE₁ hBE₂ (a N) ha ha1 t htI'
    x ℓ (d N) hd
  obtain ⟨-, -, hint, hnorm⟩ := hCI P' Bm hBm (ν N) hνI E DE D2E BE₂ hE hE2 hD2Ec hEM hBE₁ hBE₂
    (a N) ha ha1 t htI' x ℓ (d N) hd
  have hCwinv : 0 ≤ Cw⁻¹ := inv_nonneg.2 (by linarith)
  have hw0 : ∀ s ∈ Icc 0 t, ∀ z : Phase1,
      0 ≤ testW P' Bm (ν N) E f₀ φ (a N) x ℓ (d N) t s (toPhaseL z) :=
    fun s hs z => hCwinv.trans (hwb s hs (toPhaseL z)).1
  exact hN0 N (le_of_max_le_left hN) hN1' P ℱ hW' hae hψ hξ hζ hζa hb hbpos hE hEM hE2 hD2Ec
    hBE₁ hBE₂ hη hη2 hχ hχ2 hR hp hY₀ hY hlaw ht htT hw12 hbw hw0
    (fun s hs z => by
      rw [abs_of_nonneg (hw0 s hs z)]; exact (hwb s hs (toPhaseL z)).2)
    (fun s hs z => (hK s hs z).2) hint hnorm
    (fun s hs => (hA s hs).2.2.trans (by
      have : 0 ≤ CA * |d N| * (a N ^ 3)⁻¹ := by positivity
      nlinarith))

end TerminalFieldCoulomb.Hierarchy
