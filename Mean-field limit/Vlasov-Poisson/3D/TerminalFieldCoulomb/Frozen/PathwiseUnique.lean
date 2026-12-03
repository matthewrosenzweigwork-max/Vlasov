import Mathlib
import TerminalFieldCoulomb.Frozen.IsGlobalCollisionFreeSolution

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Pathwise uniqueness of global collision-free strong solutions. -/
def PathwiseUnique {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ) (ν : ℝ)
    (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space) : Prop :=
  ∀ X V X' V', IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V →
    IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X' V' →
      ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω ∧ V t ω = V' t ω

end TerminalFieldCoulomb
