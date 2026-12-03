import Mathlib
import TerminalFieldCoulomb.Frozen.Phase

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Velocity component. -/
def Phase.vel (z : Phase) : Space := (WithLp.ofLp z).2

end TerminalFieldCoulomb
