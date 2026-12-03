import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitBarrier
import TerminalFieldCoulomb.Hierarchy.JLimitLaw

/-!
# The limit `j → ∞` at fixed `N, ζ` (`hier_j_limit`; the corresponding source passage, the corresponding source passage)

Source (the corresponding source passage): "The constants in eq:barrier and eq:ordinary only used the uniform boundedness of
the prescribed field and, for the mark bounds, its first spatial derivative. Compact weak lower
semicontinuity gives the ordinary norm bound for the limiting initial datum and prescribed field."
DEPGRAPH `hier_j_limit`, SOURCE_CONCLUSION: "barrier and ordinary bounds hold for the limiting
initial datum and prescribed field".

`hier_j_limit`: both branches with common `L₀` and common `B_*` (the maximum of the two branch
constants; the bounds are monotone in `B_* > 0`):
* barrier branch (`hier_j_limit_barrier`): eq:barrier for the prescribed test marks built from
  the limit field and normalized with `f₀`, `0 < t ≤ T`;
* ordinary branch (`hier_j_limit_ordinary_law`): eq:ordinary (`w = 1`, `1 ≤ k ≤ N`) for the
  density `auxDens`, identified as the law of `Y_s`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u

/-- **hier_j_limit** (the corresponding source passage): eq:barrier (prescribed test marks of the limit field, normalized with
`f₀`) and eq:ordinary (law of `Y_s`) for the limiting admissible launch density `f₀` and the
limiting `C¹` prescribed field, with common `L₀` and `B_*`. -/
theorem hier_j_limit {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {φ : Space → ℝ}
    (hφ : IsRadialMollifier φ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME BE : ℝ, 0 ≤ BE →
    ∃ Bs Cs CA : ℝ, 0 < Bs ∧ 0 ≤ Cs ∧ 1 ≤ CA ∧
    (∀ (q ν a d : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 / ν N) atTop (𝓝 0) →
      Tendsto (fun N => Comparison.kappa (a N) (q N) * (CA * |d N| * T * (a N ^ 3)⁻¹)) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_hζ : 0 < ζ) (_hζa : ζ < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME)
        (_hBE : ∀ t x, ‖DE t x‖ ≤ BE)
        (_huc : ∀ ε > 0, ∃ δ > 0, ∀ r x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε)
        {η χ : ℝ → ℝ} {R p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ R) (_hp : 1 / 2 ≤ p)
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
                  (Comparison.kappa (a N) (q N) + b u)))) ∧
    (∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
      (∀ᶠ N in atTop, 0 < ν N ∧ ν N ≤ 1) →
      Tendsto (fun N => q N * Comparison.kappa (a N) (q N) ^ 2 * (1 + 2 * Rs N) ^ 16 / ν N) atTop
        (𝓝 0) →
      ∃ N0 : ℕ, ∀ N, N0 ≤ N → 1 ≤ N →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ψ : Space → ℝ} {ξ : ℝ → ℝ} {ζ : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
        (_hψ : IsRadialMollifier ψ) (_hξ : IsClipProfile ξ) (_hζ : 0 < ζ) (_hζa : ζ < a N)
        (_hb : Continuous b) (_hbpos : ∀ s, 0 < b s) {DE : ℝ → Space → Space →L[ℝ] Space}
        (_hE : IsC1SpaceField E DE) (_hEM : ∀ s x, ‖E s x‖ ≤ ME) {BE₁ : ℝ}
        (_hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hR : 1 ≤ Rs N) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) Y₀ (fun _ => ⊤) Y)
        (_hlaw : P.map Y₀ =
          volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η (Rs N) p f₀ y))
        {t : ℝ} (_ht : 0 ≤ t) (_htT : t ≤ T),
      ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
        (∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ (a N) b E N)
          (noiseVec N (ν N)) (fun s => W' s ω) y t) = y) ∧
        (∀ s, 0 ≤ s →
          (∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
            ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s z * h z) ∧
          Measurable (auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s) ∧
          (∀ z, 0 ≤ auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s z) ∧
          Integrable (auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s) ∧
          ∫ z, auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s z = 1) ∧
        ((∀ s ∈ Icc 0 t, q N * b s ^ 2 ≤ ν N) →
        ∀ k, 1 ≤ k → k ≤ N → ∀ s ∈ Icc 0 t,
          levelNormQ N (fun x => potentialSmooth ψ ζ x - potentialSmooth ψ (a N) x) (q N)
              (auxDens P (preparedDensityPS χ η (Rs N) p f₀) Ψ s) (fun _ => (1 : ℝ)) k ^ (1 / q N) ≤
            2 * Bs ^ k * ordWeight (Rs N) k)) := by
  obtain ⟨L₁, hL₁⟩ := hier_j_limit_barrier.{u} hf₀ hφ
  obtain ⟨L₂, hL₂⟩ := hier_j_limit_ordinary_law.{u} hf₀
  refine ⟨max L₁ L₂, fun L hL T hT ME BE hBE => ?_⟩
  obtain ⟨Bs₁, Cs, CA, hBs₁, hCs, hCA, hbar⟩ := hL₁ L ((le_max_left _ _).trans hL) hT ME BE hBE
  obtain ⟨Bs₂, hBs₂, hord⟩ := hL₂ L ((le_max_right _ _).trans hL) hT ME
  refine ⟨max Bs₁ Bs₂, Cs, CA, lt_max_of_lt_left hBs₁, hCs, hCA, ?_, ?_⟩
  · intro q ν a d hq hν h1 h2
    obtain ⟨N0, hN0⟩ := hbar q ν a d hq hν h1 h2
    refine ⟨N0, fun N hN hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb hbpos DE hE hEM
      hBE₁ huc η χ R p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT ha1 x ℓ hd Ω' _ P' _ Bm
      hBm => ?_⟩
    obtain ⟨Ψ, hΨ, hb⟩ := hN0 N hN hN1 P ℱ hW' hae hψ hξ hζ hζa hb hbpos hE hEM hBE₁ huc hη hη2
      hχ hχ2 hR hp hY₀ hY hlaw ht htT ha1 x ℓ hd P' Bm hBm
    refine ⟨Ψ, hΨ, fun hqb k hk s hs => (hb hqb k hk s hs).trans ?_⟩
    gcongr
    exact le_max_left _ _
  · intro q ν a Rs hq hν hlim
    obtain ⟨N0, hN0⟩ := hord q ν a Rs hq hν hlim
    refine ⟨N0, fun N hN hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb hbpos DE hE hEM
      BE₁ hBE₁ η χ p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT => ?_⟩
    obtain ⟨Ψ, hΨ, hlawY, hb⟩ := hN0 N hN hN1 P ℱ hW' hae hψ hξ hζ hζa hb hbpos hE hEM hBE₁ hη
      hη2 hχ hχ2 hR hp hY₀ hY hlaw ht htT
    refine ⟨Ψ, hΨ, hlawY, fun hqb k hk1 hk s hs => (hb hqb k hk1 hk s hs).trans ?_⟩
    have := ordWeight_pos (by linarith : (0 : ℝ) ≤ Rs N) k
    gcongr
    exact le_max_right _ _

end TerminalFieldCoulomb.Hierarchy
