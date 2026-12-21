module
public import KineticRiesz.Frozen.Shared.Config
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Integrating an estimate on balls gives a measure estimate with the same
constant. Work first with a compact set inside an open set. This avoids a
dimension-dependent loss when passing to a cover. -/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Metric Set
open scoped ENNReal NNReal

theorem measure_le_of_ball_le {d N : ℕ} (μ : Measure (Config d N)) [IsFiniteMeasure μ]
    (K : ℝ≥0∞) (hK : K ≠ ∞)
    (h : ∀ x r, 0 < r → μ (ball x r) ≤ K * volume (ball x r)) :
    μ ≤ K • volume := by

  have : (volume : Measure (Phase d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have : (volume : Measure (Config d N)).IsAddHaarMeasure := by
    rw [volume_pi]
    exact Measure.pi.isAddHaarMeasure _
  have : IsLocallyFiniteMeasure (volume : Measure (Config d N)) :=
    ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, measure_ball_lt_top⟩⟩
  have : SigmaFinite (volume : Measure (Config d N)) := inferInstance
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : (volume : Measure (Config d N)).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : (K • (volume : Measure (Config d N))).Regular := Measure.Regular.smul hK
  refine Measure.le_iff.mpr fun t _ => ?_
  rw [Set.measure_eq_iInf_isOpen t (K • volume)]
  refine le_iInf fun u => le_iInf fun htu => le_iInf fun hu => (measure_mono htu).trans ?_
  rw [hu.measure_eq_iSup_isCompact μ, Measure.smul_apply, smul_eq_mul]
  refine iSup_le fun c => iSup_le fun hcu => iSup_le fun hc => ?_
  obtain ⟨r, hr, hsub⟩ := hc.exists_thickening_subset_open hu hcu
  let B := volume (ball (0 : Config d N) r)
  let S : Set (Config d N × Config d N) := {p | dist p.1 p.2 < r}
  have hm : MeasurableSet S := isOpen_lt continuous_dist continuous_const |>.measurableSet
  apply (ENNReal.mul_le_mul_iff_right (show B ≠ 0 from (measure_ball_pos volume _ hr).ne')
    (show B ≠ ∞ from measure_ball_lt_top.ne)).mp
  calc
    B * μ c = ∫⁻ _ in c, B ∂μ := (setLIntegral_const c B).symm
    _ ≤ ((volume.restrict u).prod (μ.restrict c)) S := by
      rw [Measure.prod_apply_symm hm]
      apply setLIntegral_mono' hc.measurableSet
      intro x hx
      change B ≤ volume.restrict u (ball x r)
      rw [Measure.restrict_apply measurableSet_ball,
        inter_eq_left.mpr ((ball_subset_thickening hx r).trans hsub),
        Measure.addHaar_ball_center]
    _ ≤ ∫⁻ _ in u, (K : ℝ≥0∞) * B := by
      rw [Measure.prod_apply hm]
      apply lintegral_mono
      intro x
      have heq : Prod.mk x ⁻¹' S = ball x r := by
        ext y
        change dist x y < r ↔ dist y x < r
        rw [dist_comm]
      change (μ.restrict c) (Prod.mk x ⁻¹' S) ≤ K * B
      rw [heq]
      refine (Measure.restrict_le_self (μ := μ) (s := c) _).trans ?_
      simpa only [Measure.addHaar_ball_center, B] using h x r hr
    _ = B * ((K : ℝ≥0∞) * volume u) := by rw [setLIntegral_const]; ac_rfl

#print axioms measure_le_of_ball_le
end KineticRiesz.Pro.Round

