import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxDensityMod
import TerminalFieldCoulomb.Hierarchy.JLimitOrdinary

/-!
# The law of `Y_s` is `auxDens` for a `C¹` prescribed field (`hier_j_limit`, A73(b);
the corresponding source passage, the corresponding source passage, the corresponding source passage)

Source (the corresponding source passage): "The density given the noise history is the transported initial density." (the corresponding source passage)
"… the terminal mass estimate passes to the exact law …", which needs the norm bound of
`hier_j_limit` to be a statement about the law of the auxiliary positions.

* `auxDens_law_of_invFlow`: for a `C¹` field `E` (no second derivative), any family `Ψ` of
  homeomorphisms inverting the time-`s` `W'(ω)`-path maps gives the Lebesgue density
  `auxDens P G₀ Ψ s` of `Y_s`: `∫ h(Y_s) dP = ∫ auxDens P G₀ Ψ s · h` for every bounded measurable
  `h`, together with measurability, nonnegativity and mass one.  Proof: such `Ψ` agrees with the
  volume-preserving inverse maps of `zetaAux_marginal_density_mod` (`C¹`, Fubini), by
  `homeomorph_eq_of_leftInverse`.
* `hier_j_limit_ordinary_law`: `hier_j_limit_ordinary` with the identification of the bounded
  density as the law of `Y_s`, for the consumers `hier_zeta_limit` and `pair_impulse`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed

universe u

/-- **The law of `Y_s` is `auxDens` for a `C¹` field** (A73(b); the corresponding source passage). For any family `Ψ` of
homeomorphisms inverting the time-`s` path maps of the Brownian modification `W'`, and `s ≥ 0`,
`z ↦ ∫ G₀(Ψ_s(ω, z)) dP(ω)` is a measurable, nonnegative Lebesgue density of mass one of `Y_s`:
`∫ h(Y_s) dP = ∫ auxDens P G₀ Ψ s · h` for every bounded measurable `h`. -/
theorem auxDens_law_of_invFlow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ mΩ} {N : ℕ}
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    {ψ : Space → ℝ} {ξ : ℝ → ℝ} (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ}
    (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {ν : ℝ} {Y₀ : Ω → PS N} (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀
      (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y))
    {Ψ : ℝ → Ω → PS N ≃ₜ PS N}
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
      (noiseVec N ν) (fun s => W' s ω) y t) = y)
    {s : ℝ} (hs : 0 ≤ s) :
    (∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y s ω) ∂P = ∫ z, auxDens P G₀ Ψ s z * h z) ∧
      Measurable (auxDens P G₀ Ψ s) ∧ (∀ z, 0 ≤ auxDens P G₀ Ψ s z) ∧
      Integrable (auxDens P G₀ Ψ s) ∧ ∫ z, auxDens P G₀ Ψ s z = 1 := by
  obtain ⟨Ψ', hΨ', -, hdens, h0, -, hmeas, hmass, -⟩ :=
    zetaAux_marginal_density_mod hW' hae hψ hξ hζ ha hb hbpos hE hY₀ hY hG₀m hG₀0 hlaw
  have heq : auxDens P G₀ Ψ s = auxDens P G₀ Ψ' s := by
    funext z
    unfold auxDens
    have : ∀ ω, Ψ s ω = Ψ' s ω := fun ω =>
      homeomorph_eq_of_leftInverse (hΨ s hs ω) ((hΨ' s hs ω).2)
    simp only [this]
  rw [heq]
  refine ⟨fun h hh hc => hdens s hs h hh hc, hmeas s hs, fun z => h0 s z, ?_, hmass s hs⟩
  exact Integrable.of_integral_ne_zero (by unfold auxDens; rw [hmass s hs]; exact one_ne_zero)

/-- **hier_j_limit, ordinary branch, as a statement about the law of `Y_s`** (the corresponding source passage, the corresponding source passage;
A73(b)). `hier_j_limit_ordinary` with, in addition, for every `s ≥ 0`: `auxDens P G₀ Ψ s`
(`G₀` the prepared density of `f₀`) is the Lebesgue density of `Y_s`
(`∫ h(Y_s) dP = ∫ auxDens P G₀ Ψ s · h` for bounded measurable `h`), measurable, nonnegative,
integrable and of mass one. The eq:ordinary bound `M_k(s)^{1/q} ≤ 2 B_*^k (1 + 2R/k)^{8k}` is
for that same density. -/
theorem hier_j_limit_ordinary_law {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ {T : ℝ}, 0 < T → ∀ ME : ℝ,
    ∃ Bs : ℝ, 0 < Bs ∧
    ∀ (q ν a Rs : ℕ → ℝ), (∀ᶠ N in atTop, 4 ≤ q N) →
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
            2 * Bs ^ k * ordWeight (Rs N) k) := by
  obtain ⟨L₀, hL₀⟩ := hier_j_limit_ordinary.{u} hf₀
  refine ⟨max L₀ 0, fun L hL T hT ME => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨Bs, hBs, h⟩ := hL₀ L ((le_max_left _ _).trans hL) hT ME
  refine ⟨Bs, hBs, fun q ν a Rs hq hν hlim => ?_⟩
  obtain ⟨N0, hN0⟩ := h q ν a Rs hq hν hlim
  refine ⟨N0, fun N hN hN1 Ω mΩ P _ ℱ W W' hW' hae ψ ξ ζ b E hψ hξ hζ hζa hb hbpos DE hE hEM
    BE₁ hBE₁ η χ p hη hη2 hχ hχ2 hR hp Y₀ hY₀ Y hY hlaw t ht htT => ?_⟩
  obtain ⟨Ψ, hΨ, hbd⟩ := hN0 N hN hN1 P ℱ hW' hae hψ hξ hζ hζa hb hbpos hE hEM hBE₁ hη hη2 hχ
    hχ2 hR hp hY₀ hY hlaw ht htT
  have hR0 : 0 < Rs N := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨Ψ, hΨ, fun s hs => ?_, hbd⟩
  exact auxDens_law_of_invFlow hW' hae hψ hξ hζ (hζ.trans hζa) hb hbpos hE hY₀ hY
    (continuous_preparedDensityPS hf₀ hη hL0 hχ hR0 hN1).measurable
    (preparedDensityPS_nonneg hf₀ hχ hp0.le) hlaw hΨ hs

end TerminalFieldCoulomb.Hierarchy
