import Mathlib
import TerminalFieldCoulomb.Frozen.Space

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Phase space `ℝ⁶ = ℝ³ × ℝ³` with the Euclidean (`L²`) product distance (the corresponding source passage). -/
@[reducible] def Phase := WithLp 2 (Space × Space)

end TerminalFieldCoulomb
