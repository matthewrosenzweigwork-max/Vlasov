import Mathlib
import TerminalFieldCoulomb.Frozen.Phase

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Path space `𝒞 = C([0,T]; ℝ⁶)` with the supremum distance (the corresponding source passage). -/
@[reducible] def PathSpace (T : ℝ) := C(Icc (0 : ℝ) T, Phase)

end TerminalFieldCoulomb
