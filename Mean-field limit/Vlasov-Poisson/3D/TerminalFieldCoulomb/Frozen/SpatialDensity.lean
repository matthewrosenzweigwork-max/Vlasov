import Mathlib
import TerminalFieldCoulomb.Frozen.PhasePoint

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- `ρ(t,x) = ∫ f(t,x,v) dv`. -/
noncomputable def spatialDensity (f : ℝ → Phase → ℝ) (t : ℝ) (x : Space) : ℝ :=
  ∫ v, f t (phase x v)

end TerminalFieldCoulomb
