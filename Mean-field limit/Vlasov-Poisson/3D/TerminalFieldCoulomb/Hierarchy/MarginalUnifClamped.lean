import Mathlib
import TerminalFieldCoulomb.Hierarchy.MarginalWeightUnif
import TerminalFieldCoulomb.Hierarchy.LqRegular
import TerminalFieldCoulomb.Hierarchy.MarkedLevels

/-!
# Uniform-in-time constants for the clamped level-cast marginals (A51(c); the corresponding source passage)

`markedMarginal_unif_clamped`: for one `N`-particle system and a level `k + m = N`, there are
constants (depending on `p`, `B`, `T` and the data, NOT on `r`) such that for EVERY `r : ℝ` the
time-clamped marginal `H_r = markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r))`
is `C²` with `|H_r|, ‖DH_r‖, ‖D²H_r‖ ≤ c₀, c₁, c₂` and `(1 + ‖Z‖)^p`-weighted masses of
`|H_r|, ‖DH_r‖, ‖D²H_r‖` at most `d₀, d₁, d₂`. This is the uniform `c` of
`integrable_retWeight_rpow_mul_unif` (from `zetaAux_markedMarginal_C2` and
`zetaAux_markedMarginal_polyWeight_unif`, whose constants are uniform in `t ∈ [0, T]`, `Ψ`, `w`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- **Uniform constants for the clamped level-cast marginal** (A51(c)). -/
theorem markedMarginal_unif_clamped [IsProbabilityMeasure P] {N : ℕ} (k m : ℕ) (hkm : k + m = N)
    {W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ} (hW' : HRS.IsBrownianFiltration P ℱ W')
    (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hE : IsC1SpaceField E DE) (hE2 : ∀ t x, HasFDerivAt (DE t) (D2E t x) x)
    (hD2Ec : Continuous (uncurry D2E)) {BE₁ BE₂ : ℝ} (hBE₁ : ∀ t x, ‖DE t x‖ ≤ BE₁)
    (hBE₂ : ∀ t x, ‖D2E t x‖ ≤ BE₂) {ME : ℝ} (hEM : ∀ s x, ‖E s x‖ ≤ ME) (ν : ℝ)
    {G₀ : PS N → ℝ} (hG₀ : ContDiff ℝ 2 G₀) (hG₀s : HasCompactSupport G₀) {T : ℝ}
    (hT : 0 ≤ T) (Ψ : ℝ → Ω → PS N ≃ₜ PS N)
    (hΨ : ∀ t, 0 ≤ t → ∀ ω y, Ψ t ω (HRS.picardLim (zetaAuxDrift ψ ξ ζ a b E N)
        (noiseVec N ν) (fun s => W' s ω) y t) = y)
    (hjm : ∀ t, 0 ≤ t → Measurable fun p : Ω × PS N => Ψ t p.1 p.2)
    {w : ℝ → Phase1 → ℝ} (hwm : ∀ s ∈ Icc 0 T, Measurable (w s)) {B : ℝ}
    (hwB : ∀ s ∈ Icc 0 T, ∀ z, |w s z| ≤ B) (p : ℕ) :
    ∃ c₀ c₁ c₂ d₀ d₁ d₂ : ℝ, ∀ r : ℝ,
      ContDiff ℝ 2 (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r))) ∧
      (∀ Z, ‖markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)) Z‖ ≤ c₀) ∧
      (∀ Z, ‖fderiv ℝ (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r))
        (w (tclamp T r))) Z‖ ≤ c₁) ∧
      (∀ Z, ‖fderiv ℝ (fderiv ℝ (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r))
        (w (tclamp T r)))) Z‖ ≤ c₂) ∧
      (∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) *
        ‖markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r)) (w (tclamp T r)) Z‖ₑ ≤
          ENNReal.ofReal d₀) ∧
      (∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) *
        ‖fderiv ℝ (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r))
          (w (tclamp T r))) Z‖ₑ ≤ ENNReal.ofReal d₁) ∧
      (∫⁻ Z, ENNReal.ofReal ((1 + ‖Z‖) ^ p) *
        ‖fderiv ℝ (fderiv ℝ (markedMarginalCast k m hkm (auxDens P G₀ Ψ (tclamp T r))
          (w (tclamp T r)))) Z‖ₑ ≤ ENNReal.ofReal d₂) := by
  subst hkm
  obtain ⟨c₀, c₁, c₂, hc⟩ := zetaAux_markedMarginal_C2 (P := P) k m hW' hψ hξ hζ ha
    hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM ν hG₀ hG₀s hT B
  obtain ⟨d₀, d₁, d₂, hd⟩ := zetaAux_markedMarginal_polyWeight_unif (P := P) k m hW' hψ hξ hζ ha
    hb hbpos hE hE2 hD2Ec hBE₁ hBE₂ hEM ν hG₀ hG₀s hT B p
  refine ⟨c₀, c₁, c₂, d₀, d₁, d₂, fun r => ?_⟩
  have hr := tclamp_mem hT r
  obtain ⟨h1, h2, h3, h4⟩ := hc hr (Ψ (tclamp T r)) (hΨ _ hr.1) (hjm _ hr.1) (hwm _ hr) (hwB _ hr)
  obtain ⟨e1, e2, e3⟩ := hd hr (Ψ (tclamp T r)) (hΨ _ hr.1) (hjm _ hr.1) (hwm _ hr) (hwB _ hr)
  simp only [markedMarginalCast, castPS_rfl, auxDens]
  exact ⟨h1, h2, h3, h4, e1, e2, e3⟩

end TerminalFieldCoulomb.Hierarchy
