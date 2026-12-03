import Mathlib
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum
import TerminalFieldCoulomb.Frozen.IsC1VlasovPoissonSolution
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Frozen.IsCharacteristicFlow
import TerminalFieldCoulomb.Wellposed.CharacteristicFlow

 





namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Provider

/-- Existence and uniqueness on `[0, T]` of the characteristic flow of a classical VP solution. -/
theorem exists_unique_characteristicFlow_proof {T : ℝ} (hT : 0 < T := by assumption)
    {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀ := by assumption) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f := by assumption)
    (hfs : HasLocallyBoundedSupport f := by assumption) :
    ∃ Φ : Phase → ℝ → Phase, IsCharacteristicFlow T f Φ ∧
      ∀ Ψ : Phase → ℝ → Phase, IsCharacteristicFlow T f Ψ → ∀ z, ∀ s ∈ Icc (0 : ℝ) T, Ψ z s = Φ z s :=
  Wellposed.exists_unique_characteristicFlow_main T hT f₀ hf₀ f hf hfs

end Provider

end TerminalFieldCoulomb
