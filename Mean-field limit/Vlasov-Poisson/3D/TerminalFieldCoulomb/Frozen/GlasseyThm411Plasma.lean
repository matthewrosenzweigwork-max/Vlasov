import Mathlib
import TerminalFieldCoulomb.Frozen.IsC1VlasovPoissonSolution
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Provider.GlasseyThm411Plasma

 




namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Repulsive Vlasov–Poisson well-posedness for nonnegative compactly supported `C¹` data,
in the class of classical solutions with locally bounded phase-space support. This is the
plasma case of Glassey, *The Cauchy Problem in Kinetic Theory* (SIAM 1996), Theorem 4.1.1
(p. 118) with equation (4.1) (p. 117), with the finite-horizon support property used here. -/
theorem glassey_thm_4_1_1_plasma (F₀ : Phase → ℝ) (h0 : ∀ z, 0 ≤ F₀ z)
    (h1 : ContDiff ℝ 1 F₀) (hc : HasCompactSupport F₀) :
    ∃ F : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ F ∧ HasLocallyBoundedSupport F) ∧
      ∀ G : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ G → HasLocallyBoundedSupport G →
          ∀ t, 0 ≤ t → G t = F t :=

  by exact TerminalFieldCoulomb.Provider.glassey_thm_4_1_1_plasma_proof


end TerminalFieldCoulomb

