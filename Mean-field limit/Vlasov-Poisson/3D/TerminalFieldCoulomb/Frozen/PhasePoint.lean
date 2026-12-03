import Mathlib
import TerminalFieldCoulomb.Frozen.Phase

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- The phase point `(x, v)`. -/
def phase (x v : Space) : Phase := WithLp.toLp 2 (x, v)

end TerminalFieldCoulomb
