import Mathlib
import TerminalFieldCoulomb.Frozen.Phase

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Position component. -/
def Phase.pos (z : Phase) : Space := (WithLp.ofLp z).1

end TerminalFieldCoulomb
