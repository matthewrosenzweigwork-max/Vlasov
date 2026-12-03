import Mathlib
import TerminalFieldCoulomb.Frozen.IsCoupling

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- `W_p(μ,ν) = inf_π ‖d‖_{Lᵖ(π)}` in `ℝ≥0∞`. -/
noncomputable def wasserstein {X : Type*} [MeasurableSpace X] [EDist X] (p : ℝ≥0∞)
    (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), eLpNorm (fun z : X × X => edist z.1 z.2) p π

end TerminalFieldCoulomb
