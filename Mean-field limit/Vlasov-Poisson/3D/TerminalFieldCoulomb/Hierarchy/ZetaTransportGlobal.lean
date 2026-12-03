import Mathlib
import TerminalFieldCoulomb.Hierarchy.ZetaForceC1

/-!
# Global path solutions for the transported-density statement (advisory A27 (d))

`zetaAuxPath_transported_density` and `measurePreserving_zetaAuxPath` take as hypothesis a family
`Y y₀` of global path solutions from every initial point.  For a continuous noise path with
`W 0 = 0` such a family exists (`HRS.exists_ode_additive_global`, globally Lipschitz ζ-drift);
the corollaries below discharge that hypothesis.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal ContDiff
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

variable {ψ : Space → ℝ} {ξ : ℝ → ℝ}

/-- A family of global path solutions of the ζ-regularized auxiliary system, one from every
initial point, for a continuous noise path vanishing at `0`. -/
theorem exists_zetaAuxPath_family (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} (hE : IsLipSpaceField E) (N : ℕ) (ν : ℝ)
    {W : ℝ≥0 → Fin N × Fin 3 → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) :
    ∃ Y : PS N → ℝ → PS N, ∀ y₀,
      HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) W y₀ ⊤ (Y y₀) :=
  ⟨fun y₀ => (HRS.exists_ode_additive_global _
      (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N) (noiseVec N ν) W hW hW0 y₀).choose,
    fun y₀ => (HRS.exists_ode_additive_global _
      (isLipschitzDrift_zetaAuxDrift hψ hξ hζ ha hb hbpos hE N) (noiseVec N ν) W hW hW0
        y₀).choose_spec⟩

/-- `zetaAuxPath_transported_density` with the solution family supplied. -/
theorem zetaAuxPath_transported_density_global (hψ : IsRadialMollifier ψ) (hξ : IsClipProfile ξ)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) {b : ℝ → ℝ} (hb : Continuous b) (hbpos : ∀ s, 0 < b s)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    (N : ℕ) (ν : ℝ) {W : ℝ≥0 → Fin N × Fin 3 → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) :
    ∃ Y : PS N → ℝ → PS N,
      (∀ y₀, HRS.IsPathSolution (zetaAuxDrift ψ ξ ζ a b E N) (noiseVec N ν) W y₀ ⊤ (Y y₀)) ∧
      ∀ t : ℝ, 0 ≤ t →
        MeasurePreserving (fun y₀ => Y y₀ t) volume volume ∧
        ∃ Ψ : PS N ≃ₜ PS N, MeasurePreserving Ψ volume volume ∧ (∀ y₀, Ψ (Y y₀ t) = y₀) ∧
          (∀ z, Y (Ψ z) t = z) ∧ ∀ g G₀ : PS N → ℝ,
            ∫ y₀, g (Y y₀ t) * G₀ y₀ = ∫ z, g z * G₀ (Ψ z) := by
  obtain ⟨Y, hY⟩ := exists_zetaAuxPath_family hψ hξ hζ ha hb hbpos hE.toIsLipSpaceField N ν hW hW0
  exact ⟨Y, hY, fun t ht =>
    ⟨measurePreserving_zetaAuxPath hψ hξ hζ ha hb hbpos hE N hW hY ht,
      zetaAuxPath_transported_density hψ hξ hζ ha hb hbpos hE N hW hY ht⟩⟩

end TerminalFieldCoulomb.Hierarchy
