import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.SupportApriori
import TerminalFieldCoulomb.Glassey.Analytic.EnergyConservation

/-!
# Discharging the finite-horizon energy shape `hEn`

The reviewed `Analytic.energy_bounds_finite_horizon_of_transport` has exactly the statement
consumed as `hEn` by `support_apriori_of_energy` and `glassey_thm_4_1_1_plasma_of_energy_of_lip`.

* `support_apriori`: per-horizon support radius for field-form solutions (graph nodes
  `g_velocity_support`, `g_support_compact`), unconditional.
* `glassey_thm_4_1_1_plasma_of_lip`: the frozen E1 conclusion verbatim, conditional ONLY on the a
  priori Lipschitz bound `hlip` (classical obligation (6)). Does NOT prove the frozen theorem.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function

/-- **A priori support bound** for field-form solutions (unconditional). -/
theorem support_apriori {F₀ : Phase → ℝ} (h0 : ∀ z, 0 ≤ F₀ z) (h1 : ContDiff ℝ 1 F₀)
    (hc : HasCompactSupport F₀) (N : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ T ∈ Icc 0 N, ∀ E, IsFieldSol (1 / (4 * Real.pi)) F₀ T E →
      ∀ t ∈ Icc 0 T, ∀ x v, transportSol F₀ E t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R :=
  support_apriori_of_energy Analytic.energy_bounds_finite_horizon_of_transport h0 h1 hc N

/-- **Conditional helper for the frozen E1 statement**: conditional only on `hlip`. -/
theorem glassey_thm_4_1_1_plasma_of_lip
    (F₀ : Phase → ℝ) (h0 : ∀ z, 0 ≤ F₀ z) (h1 : ContDiff ℝ 1 F₀) (hc : HasCompactSupport F₀)
    (hlip : ∀ N : ℝ, 0 ≤ N → ∃ L : ℝ, 0 ≤ L ∧
      ∀ T ∈ Icc 0 N, ∀ E, IsFieldSol (1 / (4 * Real.pi)) F₀ T E → ∀ t ∈ Icc 0 T,
        ∀ z z', |transportSol F₀ E t z - transportSol F₀ E t z'| ≤ L * ‖z - z'‖) :
    ∃ F : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ F ∧ HasLocallyBoundedSupport F) ∧
      ∀ G : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ G → HasLocallyBoundedSupport G →
          ∀ t, 0 ≤ t → G t = F t :=
  glassey_thm_4_1_1_plasma_of_energy_of_lip Analytic.energy_bounds_finite_horizon_of_transport
    F₀ h0 h1 hc hlip

end TerminalFieldCoulomb.Glassey
