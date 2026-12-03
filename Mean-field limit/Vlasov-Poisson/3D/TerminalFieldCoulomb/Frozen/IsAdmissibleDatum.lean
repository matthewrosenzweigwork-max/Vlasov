import Mathlib
import TerminalFieldCoulomb.Frozen.Phase

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- `f₀` is a nonnegative probability density in `C¹_c(ℝ⁶)`:
nonnegative, `C¹`, compactly supported, total mass one. -/
def IsAdmissibleDatum (f₀ : Phase → ℝ) : Prop :=
  (∀ z, 0 ≤ f₀ z) ∧ ContDiff ℝ 1 f₀ ∧ HasCompactSupport f₀ ∧ ∫ z, f₀ z = 1

end TerminalFieldCoulomb
