import Mathlib
import TerminalFieldCoulomb.Frozen.DensityLaw
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum

/-!
# Facts about `densityLaw f₀` for an admissible datum
-/

namespace TerminalFieldCoulomb.Transport

open MeasureTheory
open scoped ENNReal

theorem isProbabilityMeasure_densityLaw {f₀ : Phase → ℝ} (h : IsAdmissibleDatum f₀) :
    IsProbabilityMeasure (densityLaw f₀) := by
  obtain ⟨h0, hc, hs, h1⟩ := h
  have hint : Integrable f₀ := (hc.continuous).integrable_of_hasCompactSupport hs
  refine ⟨?_⟩
  unfold densityLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall h0), h1]
  simp

theorem exists_densityLaw_compl_closedBall {f₀ : Phase → ℝ} (h : IsAdmissibleDatum f₀) :
    ∃ R : ℝ, 0 < R ∧ densityLaw f₀ (Metric.closedBall (0 : Phase) R)ᶜ = 0 := by
  obtain ⟨h0, hc, hs, h1⟩ := h
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Phase)
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  unfold densityLaw
  have hm : MeasurableSet (Metric.closedBall (0 : Phase) (max R 1))ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  rw [withDensity_apply _ hm]
  refine (setLIntegral_congr_fun hm (g := fun _ => 0) fun z hz => ?_).trans (by simp)
  have hz' : z ∉ tsupport f₀ := fun hmem =>
    hz (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hmem))
  have : f₀ z = 0 := image_eq_zero_of_notMem_tsupport hz'
  simp [this]

end TerminalFieldCoulomb.Transport
