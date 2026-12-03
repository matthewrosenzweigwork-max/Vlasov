import Mathlib
import TerminalFieldCoulomb.Frozen.CoulombForce

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Pair force `N⁻¹ ∑_{j ≠ i} K(xᵢ - xⱼ)`. -/
noncomputable def pairForce (N : ℕ) (x : Fin N → Space) (i : Fin N) : Space :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, coulombForce (x i - x j)

end TerminalFieldCoulomb
