import Mathlib
import TerminalFieldCoulomb.Frozen.PhasePoint

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- On every finite horizon the phase-space support is bounded: Glassey's `Q(t) < ∞`
together with (4.3)–(4.4) (`|X(0) − x| ≤ t Q(t)`), as used at the corresponding source passage. -/
def HasLocallyBoundedSupport (f : ℝ → Phase → ℝ) : Prop :=
  ∀ T : ℝ, ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ x v, f t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R

end TerminalFieldCoulomb
