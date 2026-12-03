import Mathlib
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum
import TerminalFieldCoulomb.Frozen.IsC1VlasovPoissonSolution
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Wellposed.Rescaling

 






namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Provider

/-- Well-posedness in the manuscript's normalization (the corresponding source passage, the corresponding source passage), proved from E1 by rescaling. -/
theorem exists_unique_classicalVP_proof {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀ := by assumption) :
    ∃ f : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution 1 f₀ f ∧ HasLocallyBoundedSupport f) ∧
      ∀ g : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution 1 f₀ g → HasLocallyBoundedSupport g →
          ∀ t, 0 ≤ t → g t = f t :=
  Wellposed.exists_unique_classicalVP_main f₀ hf₀

end Provider

end TerminalFieldCoulomb
