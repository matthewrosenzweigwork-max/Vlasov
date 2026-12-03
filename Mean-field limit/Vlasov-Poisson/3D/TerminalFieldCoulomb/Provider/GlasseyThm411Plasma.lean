import Mathlib
import TerminalFieldCoulomb.Frozen.IsC1VlasovPoissonSolution
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Glassey.Classical.LipAprioriAssembly

 






namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Provider

/-- Glassey (SIAM 1996), Theorem 4.1.1 with eq. (4.1), plasma case `γ = +1`, for `C¹_c` data, in the
frozen class — proved internally (no trusted input). -/
theorem glassey_thm_4_1_1_plasma_proof {F₀ : Phase → ℝ} (h0 : ∀ z, 0 ≤ F₀ z := by assumption)
    (h1 : ContDiff ℝ 1 F₀ := by assumption) (hc : HasCompactSupport F₀ := by assumption) :
    ∃ F : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ F ∧ HasLocallyBoundedSupport F) ∧
      ∀ G : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ G → HasLocallyBoundedSupport G →
          ∀ t, 0 ≤ t → G t = F t :=
  Glassey.glassey_thm_4_1_1_plasma_proof F₀ h0 h1 hc

end Provider

end TerminalFieldCoulomb
