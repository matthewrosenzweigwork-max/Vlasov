import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaTransportGlobal

/-!
# Support and weighted integrability of the transported density at a fixed noise path
(supporting estimate `hier_smooth_regularity`, partial; manuscript the corresponding source passage)

Source (the corresponding source passage): "The density given the noise history is the transported initial density. It …
[is] bounded and supported in the boxes … Fubini therefore gives integrability of the densities …
against every polynomial weight."

Here, at a fixed continuous noise path (`W 0 = 0`) and time `t ≥ 0`, for a continuous compactly
supported initial density `G₀`, the transported density `G₀ ∘ Ψ_t` is continuous, compactly
supported (its support is the image of `supp G₀` under the path map), bounded by `sup |G₀|`, and
integrable against every continuous weight (in particular every polynomial weight).  The
deterministic box form (uniform in the noise) and the Fubini step over the noise are not covered.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal ContDiff
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- Properties of `G₀ ∘ Ψ` for a homeomorphism `Ψ` with inverse map `Y`. -/
theorem transported_density_props {N : ℕ} (Ψ : PS N ≃ₜ PS N) {Yt : PS N → PS N}
    (hYt : ∀ z, Yt (Ψ z) = z) {G₀ : PS N → ℝ} (hG : Continuous G₀) (hGs : HasCompactSupport G₀) :
    Continuous (fun z => G₀ (Ψ z)) ∧ HasCompactSupport (fun z => G₀ (Ψ z)) ∧
      support (fun z => G₀ (Ψ z)) ⊆ Yt '' support G₀ ∧
      (∃ M : ℝ, ∀ z, |G₀ (Ψ z)| ≤ M) ∧
      ∀ p : PS N → ℝ, Continuous p → Integrable (fun z => p z * G₀ (Ψ z)) := by
  have hc : Continuous (fun z => G₀ (Ψ z)) := hG.comp Ψ.continuous
  have hcs : HasCompactSupport (fun z => G₀ (Ψ z)) := hGs.comp_homeomorph Ψ
  refine ⟨hc, hcs, fun z hz => ⟨Ψ z, hz, hYt z⟩, ?_, fun p hp => ?_⟩
  · obtain ⟨M, hM⟩ := hG.bounded_above_of_compact_support hGs
    exact ⟨M, fun z => by simpa [Real.norm_eq_abs] using hM (Ψ z)⟩
  · have := Measure.prod.instIsAddHaarMeasure (volume : Measure (Cfg N))
      (volume : Measure (Cfg N))
    exact (hp.mul hc).integrable_of_hasCompactSupport hcs.mul_left

/-- **Transported density at a fixed noise path** (the corresponding source passage, fixed-noise part): for the
ζ-regularized auxiliary flow with a `C¹` field, a continuous noise path vanishing at `0`, `t ≥ 0`
and a continuous compactly supported initial density `G₀`, the law at time `t` given the noise
has density `G₀ ∘ Ψ_t`, which is continuous, compactly supported in the image of `supp G₀`,
bounded, and integrable against every continuous (e.g. polynomial) weight. -/
theorem zetaAuxPath_transported_density_weighted (hψ : IsRadialMollifier ψ)
    (hξ : IsClipProfile ξ) {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b)
    (hbpos : ∀ s, 0 < b s) {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
    (hE : IsC1SpaceField E DE) (N : ℕ) (ν : ℝ) {W : ℝ≥0 → Fin N × Fin 3 → ℝ} (hW : Continuous W)
    (hW0 : W 0 = 0) {G₀ : PS N → ℝ} (hG : Continuous G₀) (hGs : HasCompactSupport G₀) :
    ∃ Y : PS N → ℝ → PS N,
      (∀ y₀, HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) W y₀ ⊤ (Y y₀)) ∧
      ∀ t : ℝ, 0 ≤ t → ∃ Ψ : PS N ≃ₜ PS N, MeasurePreserving Ψ volume volume ∧
        (∀ g : PS N → ℝ, ∫ y₀, g (Y y₀ t) * G₀ y₀ = ∫ z, g z * G₀ (Ψ z)) ∧
        Continuous (fun z => G₀ (Ψ z)) ∧ HasCompactSupport (fun z => G₀ (Ψ z)) ∧
        support (fun z => G₀ (Ψ z)) ⊆ (fun y₀ => Y y₀ t) '' support G₀ ∧
        (∃ M : ℝ, ∀ z, |G₀ (Ψ z)| ≤ M) ∧
        ∀ p : PS N → ℝ, Continuous p → Integrable (fun z => p z * G₀ (Ψ z)) := by
  obtain ⟨Y, hY, hYt⟩ := zetaAuxPath_transported_density_global hψ hξ hζ ha hb hbpos hE N ν hW hW0
  refine ⟨Y, hY, fun t ht => ?_⟩
  obtain ⟨-, Ψ, hmp, -, h2, hint⟩ := hYt t ht
  exact ⟨Ψ, hmp, fun g => hint g G₀, transported_density_props Ψ h2 hG hGs⟩

end TerminalFieldCoulomb.Hierarchy
