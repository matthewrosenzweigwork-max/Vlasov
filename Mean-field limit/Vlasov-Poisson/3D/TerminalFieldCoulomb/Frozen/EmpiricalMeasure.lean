import Mathlib

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Empirical measure `N⁻¹ ∑ δ_{zᵢ}`. -/
noncomputable def empiricalMeasure {X : Type*} [MeasurableSpace X] {N : ℕ} (z : Fin N → X) :
    Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i)

end TerminalFieldCoulomb
