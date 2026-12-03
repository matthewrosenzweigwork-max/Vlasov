import Mathlib
import TerminalFieldCoulomb.Frozen.Space

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- `K(x) = x/|x|³ = -∇|x|⁻¹` (value `0` at `x = 0`, never used by the source). -/
noncomputable def coulombForce (x : Space) : Space := (‖x‖ ^ 3)⁻¹ • x

end TerminalFieldCoulomb
