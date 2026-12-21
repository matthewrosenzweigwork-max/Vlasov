module
public import KineticRiesz.Ext.KRLaw.Admit
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}


variable {Θ : Type} [MeasurableSpace Θ]
theorem center_map_le (C P : Measure (Pos d)) (θ : Measure Θ)
    [IsProbabilityMeasure C] [IsProbabilityMeasure P] [IsProbabilityMeasure θ]
    {M : ℝ≥0∞} (hC : C ≤ M • volume)
    (z : (Pos d × Pos d) × Θ → Pos d) (hz : Measurable z)
    (hs : ∀ x p q, z ((x,p),q) = x + z ((0,p),q)) :
    ((C.prod P).prod θ).map z ≤ M • volume := by
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [Measure.map_apply hz hS, Measure.smul_apply, smul_eq_mul,
    Measure.prod_apply_symm (hz hS)]
  apply le_trans _ (show (∫⁻ _ : Θ, M * volume S ∂θ) ≤ M * volume S by simp)
  refine lintegral_mono fun q => ?_
  have hsq : MeasurableSet ((fun y => (y,q)) ⁻¹' (z ⁻¹' S)) :=
    (measurable_id.prodMk measurable_const) (hz hS)
  rw [Measure.prod_apply_symm hsq]
  apply le_trans _ (show (∫⁻ _ : Pos d, M * volume S ∂P) ≤ M * volume S by simp)
  refine lintegral_mono fun p => ?_
  change C {x | z ((x,p),q) ∈ S} ≤ M * volume S
  rw [show (fun x => z ((x,p),q) ∈ S) = (fun x => x + z ((0,p),q) ∈ S) by funext x; rw [hs x]]
  exact (hC _).trans_eq (by
    rw [Measure.smul_apply, smul_eq_mul]
    exact congrArg (M * ·) ((measurePreserving_add_right volume (z ((0,p),q))).measure_preimage
      hS.nullMeasurableSet))

theorem boost_map_le (C P : Measure (Pos d)) (θ : Measure Θ)
    [IsProbabilityMeasure C] [IsProbabilityMeasure P] [IsProbabilityMeasure θ]
    {M : ℝ≥0∞} (hP : P ≤ M • volume)
    (z : (Pos d × Pos d) × Θ → Pos d) (hz : Measurable z)
    (hs : ∀ x p q, z ((x,p),q) = p + z ((x,0),q)) :
    ((C.prod P).prod θ).map z ≤ M • volume := by
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [Measure.map_apply hz hS, Measure.smul_apply, smul_eq_mul,
    Measure.prod_apply_symm (hz hS)]
  apply le_trans _ (show (∫⁻ _ : Θ, M * volume S ∂θ) ≤ M * volume S by simp)
  refine lintegral_mono fun q => ?_
  have hsq : MeasurableSet ((fun y => (y,q)) ⁻¹' (z ⁻¹' S)) :=
    (measurable_id.prodMk measurable_const) (hz hS)
  rw [Measure.prod_apply hsq]
  apply le_trans _ (show (∫⁻ _ : Pos d, M * volume S ∂C) ≤ M * volume S by simp)
  refine lintegral_mono fun x => ?_
  change P {p | z ((x,p),q) ∈ S} ≤ M * volume S
  rw [show (fun p => z ((x,p),q) ∈ S) = (fun p => p + z ((x,0),q) ∈ S) by funext p; rw [hs x p]]
  exact (hP _).trans_eq (by
    rw [Measure.smul_apply, smul_eq_mul]
    exact congrArg (M * ·) ((measurePreserving_add_right volume (z ((x,0),q))).measure_preimage
      hS.nullMeasurableSet))

end KineticRiesz.Pro.Round
