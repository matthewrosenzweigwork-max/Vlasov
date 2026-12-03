import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxMarginalDensity

/-!
# Dynkin / forward equation through a Brownian modification of the noise (advisory A30)

`dynkin_additive`, `zetaAux_forward_eq` and `zetaAux_marginal_density` assume
`HRS.IsBrownianFiltration P ℱ W` (every path continuous, complete filtration).  The canonical
launch and the accepted conditioned law `Q = P(·|𝒜)` give a noise `W` that is only a.s.
continuous; for them the project supplies a modification `W'` with `∀ᵐ ω, ∀ t, W' t ω = W t ω`
that is Brownian for a complete filtration (`Existence.exists_brownianFiltration`,
`accepted_brownianFiltration`).  A strong solution driven by `W` is a strong solution driven by
`W'` (`isAdditiveSDESolution_of_ae_eq_noise`), so the conclusions — which do not mention the
noise, apart from the noise paths entering `Ψ` in the density formula — transfer.

The density form `zetaAux_forward_eq` is conditional on its hypothesis `hG`; that hypothesis is
discharged by `zetaAux_marginal_density` (`zetaAux_forward_eq_of_density`, and
`zetaAux_forward_eq_of_density_mod` below).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section General

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {ℱ : Filtration ℝ mΩ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A strong solution driven by `W` is one driven by any `W'` with `W' = W` a.s. (all times). -/
theorem isAdditiveSDESolution_of_ae_eq_noise {W W' : ℝ≥0 → Ω → ι → ℝ}
    (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω) {b : ℝ → E → E} {σ : ι → E} {Y₀ : Ω → E}
    {τ : Ω → WithTop ℝ} {Y : ℝ → Ω → E}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ τ Y) :
    HRS.IsAdditiveSDESolution P ℱ W' b σ Y₀ τ Y := by
  refine ⟨hY.adapted, hY.init, hY.cont, ?_⟩
  filter_upwards [hY.eq, hae] with ω h1 h2 t ht hτ
  simp only [HRS.ofNNRealTime, h2]
  exact h1 t ht hτ

/-- **Dynkin's formula with an a.s. continuous noise** (A30): the conclusion of `dynkin_additive`
for a solution driven by `W`, given a Brownian modification `W'` of `W`. -/
theorem dynkin_additive_of_modification [IsProbabilityMeasure P] {W W' : ℝ≥0 → Ω → ι → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    {b : ℝ → E → E} (hb : Continuous (uncurry b)) {σ : ι → E} {Y₀ : Ω → E}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → E}
    (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ (fun _ => ⊤) Y)
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E → ℝ} (hf : HRS.IsC12On T univ f) {C : ℝ}
    (hfC : ∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C)
    (hDf : ∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C)
    (hG : ∀ t ∈ Icc 0 T, ∀ y, |genDrift T f b σ t y| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ ω, f t (Y t ω) ∂P = ∫ ω, f 0 (Y₀ ω) ∂P +
      ∫ s in Icc 0 t, ∫ ω, genDrift T f b σ s (Y s ω) ∂P :=
  dynkin_additive hW' hb hY₀ (isAdditiveSDESolution_of_ae_eq_noise hae hY) hT hf hfC hDf hG ht

end General

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {N : ℕ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Auxiliary marginal densities and their forward equation with an a.s. continuous noise**
(A30; the corresponding source passage, the corresponding source passage).  As `zetaAux_forward_eq_of_density`, for a solution driven by `W`, given
a Brownian modification `W'` of `W`; the inverse path maps `Ψ` are those of the `W'`-paths
(a.s. equal to the `W`-paths). -/
theorem zetaAux_forward_eq_of_density_mod [IsProbabilityMeasure P]
    {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    (hW' : HRS.IsBrownianFiltration P ℱ W') (hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {ν : ℝ} {Y₀ : Ω → PS N}
    (hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {Y : ℝ → Ω → PS N}
    (hY : HRS.IsAdditiveSDESolution P ℱ W (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) Y₀
      (fun _ => ⊤) Y)
    {G₀ : PS N → ℝ} (hG₀m : Measurable G₀) (hG₀0 : ∀ y, 0 ≤ G₀ y)
    (hlaw : P.map Y₀ = volume.withDensity fun y => ENNReal.ofReal (G₀ y)) :
    ∃ Ψ : ℝ → Ω → PS N ≃ₜ PS N,
      (∀ t, 0 ≤ t → ∀ ω, MeasurePreserving (Ψ t ω) volume volume ∧
        ∀ y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
          (fun s => W' s ω) y t) = y) ∧
      (∀ t, 0 ≤ t → ∀ h : PS N → ℝ, Measurable h → (∃ c, ∀ y, |h y| ≤ c) →
        ∫ ω, h (Y t ω) ∂P = ∫ z, (∫ ω, G₀ (Ψ t ω z) ∂P) * h z) ∧
      ∀ {T : ℝ}, 0 ≤ T → ∀ {f : ℝ → PS N → ℝ}, HRS.IsC12On T univ f → ∀ {C : ℝ},
        (∀ t ∈ Icc 0 T, ∀ y, |f t y| ≤ C) →
        (∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (f t) y‖ ≤ C) →
        (∀ t ∈ Icc 0 T, ∀ y,
          |genDrift T f (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) t y| ≤ C) →
        ∀ {t : ℝ}, t ∈ Icc 0 T →
          ∫ z, (∫ ω, G₀ (Ψ t ω z) ∂P) * f t z = (∫ z, (∫ ω, G₀ (Ψ 0 ω z) ∂P) * f 0 z) +
            ∫ s in Icc 0 t, ∫ z, (∫ ω, G₀ (Ψ s ω z) ∂P) *
              genDrift T f (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) s z := by
  have hY' := isAdditiveSDESolution_of_ae_eq_noise hae hY
  obtain ⟨Ψ, hΨ, -, hdens, -⟩ :=
    zetaAux_marginal_density hW' hψ hξ hζ ha hb hbpos hE (hY₀ 0) hY' hG₀m hG₀0 hlaw
  obtain ⟨Ψ', hΨ', hfw⟩ :=
    zetaAux_forward_eq_of_density hW' hψ hξ hζ ha hb hbpos hE hY₀ hY' hG₀m hG₀0 hlaw
  -- the inverse path maps are unique, so `Ψ' = Ψ` on `t ≥ 0`
  have huniq : ∀ t, 0 ≤ t → ∀ ω z, Ψ' t ω z = Ψ t ω z := by
    intro t ht ω z
    set Φ := fun y => HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν)
      (fun s => W' s ω) y t
    have h1 : Φ (Ψ t ω z) = z := (Ψ t ω).injective (by rw [(hΨ t ht ω).2])
    rw [← h1, (hΨ' t ht ω).2, (hΨ t ht ω).2]
  refine ⟨Ψ', hΨ', fun t ht h hh hc => ?_, @hfw⟩
  simp only [huniq t ht]
  exact hdens t ht h hh hc

end TerminalFieldCoulomb.Hierarchy
