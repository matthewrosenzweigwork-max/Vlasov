import Mathlib
import TerminalFieldCoulomb.Cube.PathPotentialPres
import TerminalFieldCoulomb.Cube.PathWeightRegular

/-!
# Clamp transfer for `presPathPotential` (A63 clamp ruling; the corresponding source passage, the corresponding source passage)

For `s ∈ [0, t]` the time-clamped `presPathPotential` and the unclamped `pathPotential` of the
transition function `u(σ, z) = P_{σ,t} φ (toPhaseL z)` give the same `pathAction` and the same
`pathWeightedDens`, since both only read the potential on `[0, s] ⊆ [0, t]`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Function MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

/-- The clamped and unclamped path potentials of the prescribed transition function agree on
`[0, t]` in the action: `pathAction` only reads `V` on `[0, s] ⊆ [0, t]` (A63 clamp ruling). -/
theorem pathAction_presPathPotential_eq {Ω₂ : Type*} [MeasurableSpace Ω₂] {N : ℕ}
    {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
    (P₂ : Measure Ω₂) (Bm : NNReal → Ω₂ → Space) (ν : ℝ) (φ : Phase → ℝ)
    (bd : ℝ → PS N → PS N) (σn : Fin N × Fin 3 → PS N) (w : ℝ≥0 → Fin N × Fin 3 → ℝ)
    {t s : ℝ} (hs : s ∈ Icc 0 t) (y : PS N) :
    pathAction bd σn (presPathPotential ψ ξ a b E N P₂ Bm ν φ t) w s y =
      pathAction bd σn (pathPotential ψ ξ a b E N
        (fun σ z => presTransition P₂ Bm ν E σ t φ (toPhaseL z))) w s y := by
  unfold pathAction
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le hs.1] at hσ
  rw [presPathPotential_eq_of_mem ⟨hσ.1, hσ.2.trans hs.2⟩]

/-- The same for the path-weighted density at times `s ∈ [0, t]`. -/
theorem pathWeightedDens_presPathPotential_eq {Ω : Type*} [MeasurableSpace Ω] {Ω₂ : Type*} [MeasurableSpace Ω₂]
    {N : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ} {E : ℝ → Space → Space}
    (P : Measure Ω) (G₀ : PS N → ℝ) (Ψ : Ω → PS N ≃ₜ PS N)
    (bd : ℝ → PS N → PS N) (σn : Fin N × Fin 3 → PS N)
    (W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ) (P₂ : Measure Ω₂) (Bm : NNReal → Ω₂ → Space) (ν : ℝ)
    (φ : Phase → ℝ) (d : ℝ) {t s : ℝ} (hs : s ∈ Icc 0 t) (z : PS N) :
    pathWeightedDens P G₀ Ψ bd σn (presPathPotential ψ ξ a b E N P₂ Bm ν φ t) W' d s z =
      pathWeightedDens P G₀ Ψ bd σn (pathPotential ψ ξ a b E N
        (fun σ z => presTransition P₂ Bm ν E σ t φ (toPhaseL z))) W' d s z := by
  unfold pathWeightedDens
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [pathAction_presPathPotential_eq P₂ Bm ν φ bd σn _ hs]

end TerminalFieldCoulomb.Cube
