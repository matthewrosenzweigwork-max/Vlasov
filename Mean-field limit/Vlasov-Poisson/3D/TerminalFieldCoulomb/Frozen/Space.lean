import Mathlib

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Physical space `ℝ³`. -/
@[reducible] def Space := EuclideanSpace ℝ (Fin 3)

end TerminalFieldCoulomb
