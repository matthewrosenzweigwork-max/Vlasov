import Mathlib

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- `π` couples `μ` and `ν`. -/
def IsCoupling {X : Type*} [MeasurableSpace X] (π : Measure (X × X)) (μ ν : Measure X) : Prop :=
  π.fst = μ ∧ π.snd = ν

end TerminalFieldCoulomb
