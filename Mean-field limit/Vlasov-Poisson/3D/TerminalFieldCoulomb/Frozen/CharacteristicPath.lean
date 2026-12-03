import Mathlib
import TerminalFieldCoulomb.Frozen.IsCharacteristicFlow
import TerminalFieldCoulomb.Frozen.ToPathSpace

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- The characteristic map `Φ⁰ : ℝ⁶ → 𝒞`. -/
def characteristicPath (T : ℝ) (f : ℝ → Phase → ℝ) (Φ : Phase → ℝ → Phase)
    (hΦ : IsCharacteristicFlow T f Φ) (z : Phase) : PathSpace T :=
  toPathSpace T (Φ z) (hΦ z).1

end TerminalFieldCoulomb
