import Mathlib
import TerminalFieldCoulomb.Frozen.LaunchFiltration
import TerminalFieldCoulomb.Frozen.PairForce

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- A global, collision-free strong solution of eq. (system) with diffusivity `ν`.
Conjuncts, in order: adapted; continuous paths; initial values; no collision; the equation. -/
def IsGlobalCollisionFreeSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (ν : ℝ) (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space)
    (X V : ℝ≥0 → Ω → Fin N → Space) : Prop :=
  (∀ t, Measurable[launchFiltration P X₀ V₀ W t] fun ω => (X t ω, V t ω)) ∧
  (∀ ω i, Continuous (fun t => X t ω i) ∧ Continuous (fun t => V t ω i)) ∧
  (∀ᵐ ω ∂P, X 0 ω = X₀ ω ∧ V 0 ω = V₀ ω) ∧
  (∀ᵐ ω ∂P, ∀ t i j, i ≠ j → X t ω i ≠ X t ω j) ∧
  (∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin N),
    IntegrableOn (fun s : ℝ => pairForce N (X s.toNNReal ω) i) (Icc 0 t) ∧
    X t ω i = X 0 ω i + (∫ s in Icc (0 : ℝ) t, V s.toNNReal ω i) ∧
    V t ω i = V 0 ω i + (∫ s in Icc (0 : ℝ) t, pairForce N (X s.toNNReal ω) i) +
      Real.sqrt (2 * ν) • W i t ω)

end TerminalFieldCoulomb
