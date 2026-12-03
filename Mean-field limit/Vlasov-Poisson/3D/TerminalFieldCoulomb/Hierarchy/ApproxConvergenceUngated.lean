import Mathlib
import TerminalFieldCoulomb.Hierarchy.ApproxConvergence
import TerminalFieldCoulomb.Existence.StandardLaunchExists

/-!
# `approx_convergence` without the launch gate (advisory A26(a))

`approx_prepared_tv` and `approx_convergence` (clause 1) state the prepared-law convergence under
`∀ standard launch → …`; the conclusion does not mention the launch.  Since a standard launch
exists for every admissible `f₀` and every `N` (`Existence.isStandardLaunch_canonical`), the gate
is discharged here: `prepared_mass_ge_half_ungated`, `approx_prepared_tv_ungated`, and
`approx_convergence_ungated` (clauses 2–4 verbatim from `approx_convergence`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped ContDiff NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed

/-- Prepared mass bound `1/2 ≤ ∫ ∏ f₀ · acceptFactor`, without the launch hypothesis. -/
theorem prepared_mass_ge_half_ungated {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ N₀ : ℕ, ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ R : ℝ, 1 ≤ R →
        1 / 2 ≤ ∫ z : Fin N → Phase, (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos) := by
  obtain ⟨L₀, hL₀⟩ := prepared_mass_ge_half hf₀
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hL₀ L hL
  refine ⟨N₀, fun η hη χ hχ N hN hN1 R hR => ?_⟩
  have := isProbabilityMeasure_launchMeasure (N := N) hf₀
  exact hN₀ η hη χ hχ N hN hN1 R hR (launchMeasure N f₀) launchX₀ launchV₀ launchW
    (isStandardLaunch_canonical hf₀)

/-- `approx_prepared_tv` without the launch hypothesis. -/
theorem approx_prepared_tv_ungated {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ fj : ℕ → Phase → ℝ, (∀ j, IsAdmissibleDatum (fj j) ∧ ContDiff ℝ ∞ (fj j)) ∧
      Tendsto (fun j => ∫ z, |fj j z - f₀ z|) atTop (𝓝 0) ∧
      ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ N₀ : ℕ, ∀ η : ℝ → ℝ, IsExcessCut η L →
        ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ R : ℝ, 1 ≤ R →
          Tendsto (fun j => ∫ z : Fin N → Phase,
            |(∏ i, fj j (z i)) * acceptFactor χ η R N (fun i => (z i).pos) /
              (∫ z' : Fin N → Phase, (∏ i, fj j (z' i)) *
                acceptFactor χ η R N (fun i => (z' i).pos)) -
            (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos) /
              (∫ z' : Fin N → Phase, (∏ i, f₀ (z' i)) *
                acceptFactor χ η R N (fun i => (z' i).pos))|)
            atTop (𝓝 0) := by
  obtain ⟨fj, hfj, hL1, L₀, hL₀⟩ := approx_prepared_tv hf₀
  refine ⟨fj, hfj, hL1, L₀, fun L hL => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hL₀ L hL
  refine ⟨N₀, fun η hη χ hχ N hN hN1 R hR => ?_⟩
  have := isProbabilityMeasure_launchMeasure (N := N) hf₀
  exact hN₀ η hη χ hχ N hN hN1 R hR (launchMeasure N f₀) launchX₀ launchV₀ launchW
    (isStandardLaunch_canonical hf₀)

/-- **`approx_convergence` with clause 1 ungated** (the corresponding source passage). -/
theorem approx_convergence_ungated {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) {ρ : ℕ → Space → ℝ} (hρ : IsMollifierSeq ρ) :
    -- 1. prepared laws
    (∃ fj : ℕ → Phase → ℝ, (∀ j, IsAdmissibleDatum (fj j) ∧ ContDiff ℝ ∞ (fj j)) ∧
      Tendsto (fun j => ∫ z, |fj j z - f₀ z|) atTop (𝓝 0) ∧
      ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ N₀ : ℕ, ∀ η : ℝ → ℝ, IsExcessCut η L →
        ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ R : ℝ, 1 ≤ R →
          Tendsto (fun j => ∫ z : Fin N → Phase,
            |(∏ i, fj j (z i)) * acceptFactor χ η R N (fun i => (z i).pos) /
              (∫ z' : Fin N → Phase, (∏ i, fj j (z' i)) *
                acceptFactor χ η R N (fun i => (z' i).pos)) -
            (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos) /
              (∫ z' : Fin N → Phase, (∏ i, f₀ (z' i)) *
                acceptFactor χ η R N (fun i => (z' i).pos))|)
            atTop (𝓝 0)) ∧
    -- 2. the fields
    (∃ DE : ℝ → Space → Space →L[ℝ] Space, IsC1SpaceField (clampField 1 f T) DE ∧
      (∀ ε > 0, ∃ δ > 0, ∀ r x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε) ∧
      TendstoUniformly (fun j (p : ℝ × Space) => spaceMollify (ρ j) (clampField 1 f T) p.1 p.2)
        (uncurry (clampField 1 f T)) atTop ∧
      TendstoUniformly (fun j (p : ℝ × Space) => spaceMollifyDeriv (ρ j) DE p.1 p.2)
        (uncurry DE) atTop) ∧
    -- 3. the regularized auxiliary paths
    (∀ (ψ : Space → ℝ) (ξ : ℝ → ℝ), IsRadialMollifier ψ → IsClipProfile ξ →
      ∀ ζ a : ℝ, 0 < ζ → 0 < a → ∀ b : ℝ → ℝ, Continuous b → (∀ s, 0 < b s) →
      ∀ (N : ℕ) (ν : ℝ) (w : ℝ≥0 → Fin N × Fin 3 → ℝ), Continuous w → w 0 = 0 →
      ∀ y₀ : PS N,
      (∃ y : ℝ → PS N, HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b (clampField 1 f T) N)
        (noiseVec N ν) w y₀ ⊤ y) ∧
      (∀ j, ∃ y : ℝ → PS N, HRS.IsPathSolution
        (zetaAuxDrift ψ ξ ζ a b (spaceMollify (ρ j) (clampField 1 f T)) N) (noiseVec N ν) w y₀ ⊤
          y) ∧
      ∀ (τ : WithTop ℝ) (τj : ℕ → WithTop ℝ) (y : ℝ → PS N) (yj : ℕ → ℝ → PS N),
        HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b (clampField 1 f T) N) (noiseVec N ν) w y₀ τ y →
        (∀ j, HRS.IsPathSolution
          (zetaAuxDrift ψ ξ ζ a b (spaceMollify (ρ j) (clampField 1 f T)) N)
          (noiseVec N ν) w y₀ (τj j) (yj j)) →
        (T : WithTop ℝ) < τ → (∀ j, (T : WithTop ℝ) < τj j) →
        TendstoUniformlyOn yj y atTop (Icc 0 T)) ∧
    -- 4. the prescribed flows and their first variations
    (∀ w : ℝ → Space, Continuous w →
      TendstoUniformlyOn
          (fun j (q : ℝ × Phase × ℝ) =>
            presFlow (spaceMollify (ρ j) (clampField 1 f T)) w q.1 q.2.1 q.2.2)
          (fun q => presFlow (clampField 1 f T) w q.1 q.2.1 q.2.2) atTop (presDomain T) ∧
        TendstoUniformlyOn
          (fun j (q : ℝ × Phase × ℝ) =>
            fderiv ℝ (fun z => presFlow (spaceMollify (ρ j) (clampField 1 f T)) w q.1 z q.2.2)
              q.2.1)
          (fun q => fderiv ℝ (fun z => presFlow (clampField 1 f T) w q.1 z q.2.2) q.2.1) atTop
          (presDomain T)) := by
  obtain ⟨-, h2, h3, h4⟩ := approx_convergence.{0} hT hf₀ hf hfs hρ
  exact ⟨approx_prepared_tv_ungated hf₀, h2, h3, h4⟩

end TerminalFieldCoulomb.Hierarchy
