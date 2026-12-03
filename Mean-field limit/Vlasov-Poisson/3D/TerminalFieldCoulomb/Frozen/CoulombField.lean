import Mathlib
import TerminalFieldCoulomb.Frozen.SpatialDensity
import TerminalFieldCoulomb.Frozen.CoulombForce

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- `(K * ρ_t)(x) = ∫ ρ(t,y) K(x-y) dy`. -/
noncomputable def coulombField (f : ℝ → Phase → ℝ) (t : ℝ) (x : Space) : Space :=
  ∫ y, spatialDensity f t y • coulombForce (x - y)

end TerminalFieldCoulomb
