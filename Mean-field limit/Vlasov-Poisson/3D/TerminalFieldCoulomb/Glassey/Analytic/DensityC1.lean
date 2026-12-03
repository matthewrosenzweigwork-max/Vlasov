import Mathlib
import TerminalFieldCoulomb.Glassey.Analytic.FieldC1
import TerminalFieldCoulomb.Glassey.Analytic.PhaseIBP

/-!
# `C¹` regularity of the spatial density of a bounded `C¹` solution (supporting estimate `g_energy`)

`ρ(t) = ∫ u(t, ·, v) dv` is `C¹` with compact support for `t ∈ [0,T]` (differentiation under the
integral sign, uniform compact support in `v`).
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open TerminalFieldCoulomb

local instance : ContinuousSMul ℝ Phase := IsBoundedSMul.continuousSMul

variable {u : ℝ → Phase → ℝ} {T R : ℝ}

theorem contDiff_spatialDensity (h : IsC1Bounded u T R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ 1 (spatialDensity u t) := by
  obtain ⟨B, Mu, hB, hMu, hsl, -⟩ := exists_bounds h
  set bound : Space → ℝ := (closedBall (0 : Space) (2 * R)).indicator (fun _ => B) with hbound
  have hbi : Integrable bound := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  set F' : Space → Space → (Space →L[ℝ] ℝ) :=
    fun y v => (sliceDeriv u t (phase y v)).comp phaseDx with hF'
  have hc : Continuous (fun z : Phase => sliceDeriv u t z) :=
    (continuousOn_sliceDeriv h.contDiffOn).comp_continuous
      (continuous_const.prodMk continuous_id) (fun z => ⟨ht.1, mem_univ _⟩)
  have hcomp : Continuous (fun L : Phase →L[ℝ] ℝ => L.comp phaseDx) :=
    ((ContinuousLinearMap.compL ℝ Space Phase ℝ).flip phaseDx).continuous
  have hF'cont : ∀ v, Continuous (fun y => F' y v) := fun v =>
    hcomp.comp (hc.comp (continuous_phase_fst v))
  have hF'contv : ∀ y, Continuous (fun v => F' y v) := fun y =>
    hcomp.comp (hc.comp (continuous_phase_snd y))
  have hF'bd : ∀ y v, ‖F' y v‖ ≤ bound v := by
    intro y v
    by_cases hv : ‖v‖ ≤ 2 * R
    · rw [hbound, Set.indicator_of_mem (show v ∈ closedBall (0 : Space) (2 * R) by simpa using hv)]
      calc ‖F' y v‖ ≤ ‖sliceDeriv u t (phase y v)‖ * ‖phaseDx‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ B * 1 := by
          refine mul_le_mul (hsl t ht _) ?_ (norm_nonneg _) hB
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => ?_)
          rw [one_mul]
          have := norm_phase_sq w 0
          show ‖phase w 0‖ ≤ ‖w‖
          nlinarith [norm_nonneg (phase w 0), norm_nonneg w, norm_zero (E := Space)]
        _ = B := mul_one _
    · have : sliceDeriv u t (phase y v) = 0 :=
        sliceDeriv_eq_zero_of_norm_gt h ht (lt_of_lt_of_le (not_le.mp hv)
          (norm_le_norm_phase_snd y v))
      rw [show F' y v = 0 by simp [hF', this]]
      simp only [norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hB) _
  have hd : ∀ y, HasFDerivAt (spatialDensity u t) (∫ v, F' y v) y := by
    intro y0
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure Space))
      (F := fun y v => u t (phase y v)) (F' := F') (x₀ := y0) (bound := bound) (s := univ) univ_mem
      (Filter.Eventually.of_forall (fun y =>
        ((continuous_slice h ht).comp (continuous_phase_snd y)).aestronglyMeasurable))
      (integrable_slice h ht y0) (hF'contv y0).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun v y _ => hF'bd y v)) hbi
      (Filter.Eventually.of_forall (fun v y _ =>
        (hasFDerivAt_slice h.contDiffOn ht.1 (phase y v)).comp y (hasFDerivAt_phase_fst v y)))
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => (hd y).differentiableAt, ?_⟩
  have : fderiv ℝ (spatialDensity u t) = fun y => ∫ v, F' y v := funext fun y => (hd y).fderiv
  rw [this]
  exact continuous_of_dominated (bound := bound) (fun y => (hF'contv y).aestronglyMeasurable)
    (fun y => Filter.Eventually.of_forall (fun v => hF'bd y v)) hbi
    (Filter.Eventually.of_forall (fun v => hF'cont v))

theorem hasCompactSupport_spatialDensity (h : IsC1Bounded u T R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasCompactSupport (spatialDensity u t) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) (fun y hy => by
    by_contra hne
    exact hy (by simpa using density_support h ht hne))

end TerminalFieldCoulomb.Glassey.Analytic
