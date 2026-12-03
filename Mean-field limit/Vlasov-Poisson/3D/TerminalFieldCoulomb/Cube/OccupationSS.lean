import Mathlib
import TerminalFieldCoulomb.Cube.OccupationKParticle
import TerminalFieldCoulomb.Cube.OccupationTailMoment

/-!
# `cube_occupation` at `s = t`: `P(A_{s,s}(x) > C_1) ≤ 2 e^{16R - N a³}` (the corresponding source passage--the corresponding source passage)

`A_{s,s}(x) = φ_a * μ_s^x = (1/N) Σ_i φ_a(x - X_i(s))` for the exact auxiliary system, with the test
mollifier `θ` (A92/A94: the occupation density is `θ_a * μ`; `θ` is independent of the drift mollifier
`ψ`).  `occupation_ss` combines `occupation_kparticle` (the corresponding source passage--the corresponding source passage) with `occ_tail_of_moments`
(the corresponding source passage--the corresponding source passage).  Quantifier shape as `hier_zeta_limit_ordinary`: `C₀` (sup of `θ`), `L₀`, `L`, `T`,
`ME`, `BE`, then `Bs`, then the parameter sequences (with the `cube_parameters` premise
`a^{-3/q} ≤ e²` eventually), then `N₀`; the constant `occC1 C₀ Bs` depends only on `θ` and `Bs`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep
  TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u

/-- **`cube_occupation` at `s = t`** (the corresponding source passage--the corresponding source passage). -/
theorem occupation_ss {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) {θ : Space → ℝ} (hθ : IsRadialMollifier θ) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ (∀ y, θ y ≤ C0) ∧
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME BE : ℝ, 0 ≤ BE →
    ∃ Bs : ℝ, 0 < Bs ∧
    ∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
        (𝓝 0) →
      (∀ᶠ N in atTop, a N ^ (-3 / q N) ≤ Real.exp 2) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_ha : 0 < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
        (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ Rs N) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (auxDrift ψ ξ (a N) b E N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (Rs N) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      (∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
      ∀ s ∈ Icc 0 t, ∀ x : Space,
        P {ω | occC1 C0 Bs < (1 / (N : ℝ)) * ∑ i : Fin N, mollScale θ (a N) (x - (Y s ω).1 i)} ≤
          ENNReal.ofReal (2 * Real.exp (16 * Rs N - N * a N ^ 3)) := by
  obtain ⟨C0, hC0, hθC⟩ := occ_exists_bound hθ
  refine ⟨C0, hC0, hθC, ?_⟩
  obtain ⟨L₀, hL₀⟩ := occupation_kparticle.{u} hf₀ hφ
  refine ⟨L₀, fun L hL T hT ME BE hBE => ?_⟩
  obtain ⟨Bs, hBs, hord⟩ := hL₀ L hL hT ME BE hBE
  refine ⟨Bs, hBs, fun q ν a Rs hq hν h1 haq => ?_⟩
  obtain ⟨N0, hN0⟩ := hord q ν a Rs hq hν h1
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hq
  obtain ⟨N3, hN3⟩ := eventually_atTop.1 haq
  refine ⟨max (max N0 N2) N3, fun N hN hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ b E hψ hξ ha hb hbpos DE hE
    hEM BE₁ hBE₁ η χ p hη hη2 hχ hχ2 hR hp Y₀ hY₀ τ Y hY hτ hYU hlaw t ht htT hqb
    s hs x => ?_⟩
  have hN02 : max N0 N2 ≤ N := le_of_max_le_left hN
  have hq4 : 4 ≤ q N := hN2 N (le_of_max_le_right hN02)
  have hq1 : 1 < q N := by linarith
  have hR0 : 0 ≤ Rs N := by linarith
  have hO := hN0 N (le_of_max_le_left hN02) hN1 P ℱ hW' hae hψ hξ ha hb hbpos hE hEM hBE₁ hη hη2
    hχ hχ2 hR hp hY₀ hY hτ hYU hlaw ht htT hqb
  have hYsm : ∀ s, Measurable (Y s) := fun s => (hY.adapted s).mono (ℱ.le s) le_rfl
  have hZ : ∀ i : Fin N, Measurable fun ω => ((Y s ω).1 i, (Y s ω).2 i) := fun i =>
    ((measurable_pi_apply i).comp (measurable_fst.comp (hYsm s))).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp (hYsm s)))
  exact occ_tail_of_moments P hN1 (fun i ω => ((Y s ω).1 i, (Y s ω).2 i)) hZ hθ hC0 hθC ha hq1
    (hN3 N (le_of_max_le_right hN)) hR0 hBs
    (fun k hk1 hkN ι G hG => hO k hk1 hkN ι s hs G hG) x

end TerminalFieldCoulomb.Cube
