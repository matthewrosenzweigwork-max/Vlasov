import Mathlib
import TerminalFieldCoulomb.Frozen.Phase

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- The measure with Lebesgue density `f` on phase space. -/
noncomputable def densityLaw (f : Phase → ℝ) : Measure Phase :=
  volume.withDensity fun z => ENNReal.ofReal (f z)

end TerminalFieldCoulomb
