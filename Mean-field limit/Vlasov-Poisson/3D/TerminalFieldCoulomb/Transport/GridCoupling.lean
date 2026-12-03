import Mathlib
import TerminalFieldCoulomb.Frozen.Wasserstein
import TerminalFieldCoulomb.Frozen.Phase
import TerminalFieldCoulomb.Transport.CellCoupling
import TerminalFieldCoulomb.Transport.Grid

/-!
# Squared `W₂` bound on phase space from the cubical grid
-/

namespace TerminalFieldCoulomb.Transport

open MeasureTheory
open scoped ENNReal NNReal

/-- The grid cell with index `κ`. -/
def gridCell (s : ℝ) (κ : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : Set Phase := {z | gridIdx s z = κ}

theorem measurable_gridIdx (s : ℝ) : Measurable (gridIdx s) := by
  have h1 : ∀ j : Fin 3, Measurable fun z : Phase => z.ofLp.1 j := fun j => by
    have : Continuous fun z : Phase => z.ofLp.1 j := by fun_prop
    exact this.measurable
  have h2 : ∀ j : Fin 3, Measurable fun z : Phase => z.ofLp.2 j := fun j => by
    have : Continuous fun z : Phase => z.ofLp.2 j := by fun_prop
    exact this.measurable
  unfold gridIdx
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_iff.2 fun j => Int.measurable_floor.comp ((h1 j).div_const s)
  · exact measurable_pi_iff.2 fun j => Int.measurable_floor.comp ((h2 j).div_const s)

theorem measurableSet_gridCell (s : ℝ) (κ : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    MeasurableSet (gridCell s κ) :=
  measurable_gridIdx s (measurableSet_singleton κ)

/-- **Grid bound.** For probability measures carried by the ball of radius `R ≤ K s`, the squared
`W₂` distance is at most `6 s²` plus `6 Q²` times the (one-sided) cell-mass errors, where
`(2K+1) s ≤ Q`. -/
theorem wasserstein_two_sq_le_grid (μ ν : Measure Phase) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 < s) {K : ℤ} {R Q : ℝ} (hR : R ≤ K * s)
    (hQ : (2 * K + 1) * s ≤ Q)
    (hμ : μ (Metric.closedBall (0 : Phase) R)ᶜ = 0) (hν : ν (Metric.closedBall (0 : Phase) R)ᶜ = 0) :
    wasserstein 2 μ ν ^ 2 ≤ ENNReal.ofReal (6 * s ^ 2) + ENNReal.ofReal (6 * Q ^ 2) *
      ∑ κ ∈ gridBox K, (μ (gridCell s κ) - ν (gridCell s κ)) := by
  have hsub : (Metric.closedBall (0 : Phase) R) ⊆ ⋃ κ ∈ gridBox K, gridCell s κ := by
    intro z hz
    simp only [Set.mem_iUnion]
    exact ⟨gridIdx s z, gridIdx_mem_gridBox hs hR (by simpa using hz), rfl⟩
  have hU : (⋃ κ ∈ gridBox K, gridCell s κ) = {z | gridIdx s z ∈ gridBox K} := by
    ext z; simp [gridCell]
  have hcomp : μ (⋃ κ ∈ gridBox K, gridCell s κ)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 hsub) hμ
  have hcomp' : ν (⋃ κ ∈ gridBox K, gridCell s κ)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 hsub) hν
  refine wasserstein_two_sq_le (by fun_prop) μ ν (gridBox K) (gridCell s)
    (measurableSet_gridCell s) ?_ hcomp hcomp' ?_ ?_
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun z hzi hzj => hij (hzi.symm.trans hzj)
  · intro i _ x hx y hy
    have := abs_sub_lt_of_gridIdx_eq hs (hx.trans hy.symm)
    exact edist_sq_le_ofReal x y (phase_dist_sq_le x y this.1 this.2)
  · intro x hx y hy
    rw [hU] at hx hy
    have := abs_sub_le_of_mem_gridBox hs hx hy
    refine edist_sq_le_ofReal x y ((phase_dist_sq_le x y this.1 this.2).trans ?_)
    have h0 : 0 ≤ (2 * (K : ℝ) + 1) * s := by
      have := (abs_nonneg _).trans (this.1 0)
      exact this
    nlinarith [hQ, h0]

end TerminalFieldCoulomb.Transport
