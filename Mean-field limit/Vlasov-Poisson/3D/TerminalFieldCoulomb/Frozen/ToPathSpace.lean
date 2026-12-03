import Mathlib
import TerminalFieldCoulomb.Frozen.PathSpace

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Restriction of a path continuous on `[0,T]` to an element of `𝒞`. -/
def toPathSpace (T : ℝ) (γ : ℝ → Phase) (h : ContinuousOn γ (Icc 0 T)) : PathSpace T :=
  ⟨fun s => γ s, continuousOn_iff_continuous_domRestrict.mp h⟩

end TerminalFieldCoulomb
