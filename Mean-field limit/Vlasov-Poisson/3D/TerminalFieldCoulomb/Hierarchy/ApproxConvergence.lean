import Mathlib
import TerminalFieldCoulomb.Hierarchy.ApproxPrepMollify
import TerminalFieldCoulomb.Hierarchy.ZetaAux
import TerminalFieldCoulomb.Hierarchy.ApproxFlows

/-!
# supporting estimate `approx_convergence` (manuscript the corresponding source passage), assembled

Source (the corresponding source passage). "At fixed `N, ζ` the prepared initial laws converge in total variation as `j → ∞`
because before normalization the `L¹` difference is at most `N ‖f_{0,j} − f_0‖₁`. From a common
initial point and noise, the regularized auxiliary paths converge uniformly by Gronwall. The
prescribed flows and their first variations converge as well, since `E_j, D_xE_j` converge
uniformly and `D_xE` is uniformly continuous."

`approx_convergence` bundles, for an admissible launch density `f₀`, its `C¹` VP solution `f`
with locally bounded support, a horizon `T ≥ 0` and any spatial mollifier sequence `ρ`
(`E = clampField 1 f T`, `E_j = spaceMollify (ρ j) E`):
1. smooth admissible mollifications `f_{0,j} → f₀` in `L¹`, and TV convergence of the prepared
   laws for all `N ≥ N₀`, `R ≥ 1` (`approx_prepared_tv`; the bound `N ‖f_{0,j} − f₀‖₁` is
   `integral_abs_prod_mul_sub_le`);
2. `E_j → E` and `D_xE_j → D_xE` uniformly on `ℝ × ℝ³`, with `D_xE` uniformly continuous in space
   uniformly in time (`approx_field_convergence`);
3. for every `0 < ζ`, `0 < a`, continuous positive threshold `b`, `N`, `ν`, continuous noise path
   `w` with `w 0 = 0` and initial point `y₀`, global path solutions of the ζ-regularized auxiliary
   systems driven by `E` and `E_j` exist, and every such family alive beyond `T` converges
   uniformly on `[0, T]` (`approx_aux_paths`);
4. for every continuous noise path `w`, the prescribed flows and their first variations converge
   uniformly on `0 ≤ s ≤ t ≤ T`, `z ∈ ℝ⁶` (`approx_prescribed_flows`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped ContDiff NNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Prescribed

/-- **supporting estimate `approx_convergence`** (the corresponding source passage). -/
theorem approx_convergence {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) {ρ : ℕ → Space → ℝ} (hρ : IsMollifierSeq ρ) :
    -- 1. prepared laws
    (∃ fj : ℕ → Phase → ℝ, (∀ j, IsAdmissibleDatum (fj j) ∧ ContDiff ℝ ∞ (fj j)) ∧
      Tendsto (fun j => ∫ z, |fj j z - f₀ z|) atTop (𝓝 0) ∧
      ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ N₀ : ℕ, ∀ η : ℝ → ℝ, IsExcessCut η L →
        ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ R : ℝ, 1 ≤ R →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
          IsStandardLaunch P N f₀ X₀ V₀ W →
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
  obtain ⟨DE, M, B, _, _, hDE, _, _, _, huc, hmol⟩ := approx_field_convergence hT hf hfs
  obtain ⟨-, hcE, hcD⟩ := hmol ρ hρ
  exact ⟨approx_prepared_tv hf₀, ⟨DE, hDE, huc, hcE, hcD⟩,
    fun ψ ξ hψ hξ ζ a hζ ha b hb hbpos N ν w hw hw0 y₀ =>
      approx_aux_paths hT hf hfs hψ hξ hζ ha hb hbpos hρ N ν hw hw0 y₀,
    fun w hw => approx_prescribed_flows hT hf hfs hρ hw⟩

end TerminalFieldCoulomb.Hierarchy
