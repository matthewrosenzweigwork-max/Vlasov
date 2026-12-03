import Mathlib
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum
import TerminalFieldCoulomb.Frozen.IsC1VlasovPoissonSolution
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Frozen.IsCharacteristicFlow
import TerminalFieldCoulomb.Provider.ExistsUniqueCharacteristicFlow

 




namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Existence and uniqueness of the characteristic flow. -/
theorem exists_unique_characteristicFlow (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ)
    (hf₀ : IsAdmissibleDatum f₀) (f : ℝ → Phase → ℝ) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) :
    ∃ Φ : Phase → ℝ → Phase, IsCharacteristicFlow T f Φ ∧
      ∀ Ψ : Phase → ℝ → Phase, IsCharacteristicFlow T f Ψ → ∀ z, ∀ s ∈ Icc (0 : ℝ) T, Ψ z s = Φ z s :=

  by exact TerminalFieldCoulomb.Provider.exists_unique_characteristicFlow_proof


end TerminalFieldCoulomb

