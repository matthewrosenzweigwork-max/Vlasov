module

public import KineticRiesz.Impl.LaneA.FieldSmooth
public import KineticRiesz.Impl.LaneE.X5dMass

/-!
# th:main approximation chain, X5d.7 (part E): convolution form of a field difference

For bounded integrable nonnegative spatial densities `ρ, ρ'`, the difference of their Riesz fields is the
convolution of the kernel with `σ = ρ - ρ'`: `E_ρ x - E_ρ' x = ∫ (ρ (x-w) - ρ' (x-w)) • K w dw`
(Lane A's `rieszField_withDensity_eq_conv`). Both integrands are integrable: the kernel is split at
radius `3` into the integrable near part and a part bounded by `1`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

variable {d : ℕ}

theorem integrable_nearK (hd : 1 ≤ d) {s r : ℝ} (hr : 0 < r) (hsd : s + 1 < d) :
    Integrable (LaneA.nearK (d := d) s r) := by
  refine ⟨(LaneA.measurable_nearK s r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => LaneA.nearK_nonneg s r y),
    LaneA.lintegral_nearK hd hr hsd]
  exact ENNReal.ofReal_lt_top

/-- Integrability of `w ↦ ρ (x - w) • K w` for bounded integrable `ρ`. -/
theorem integrable_dens_smul_force (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {ρ : Pos d → ℝ} (hρi : Integrable ρ) {R : ℝ} (hρR : ∀ y, |ρ y| ≤ R) (x : Pos d) :
    Integrable (fun w => ρ (x - w) • rieszForce s w) := by
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving
  have : (volume : Measure (Pos d)).IsNegInvariant := ⟨by rw [Measure.neg]; exact hneg.map_eq⟩
  have hρx : Integrable (fun w => ρ (x - w)) := hρi.comp_sub_left x
  have hb : Integrable (fun w => R * LaneA.nearK s 1 w + (1 : ℝ) ^ (-(s + 1)) * |ρ (x - w)|) :=
    ((integrable_nearK hd (by norm_num) hsd).const_mul R).add (hρx.abs.const_mul _)
  refine hb.mono' (hρx.aestronglyMeasurable.smul
    (LaneA.measurable_rieszForce s).aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have h := norm_force_mul_le hs (ρ := 1) one_pos w (abs_nonneg (ρ (x - w))) (hρR (x - w))
  linarith

/-- X5d.7 part E: the field difference in convolution form. -/
theorem rieszField_sub_eq_conv (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {ρ ρ' : Pos d → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hρ'0 : ∀ y, 0 ≤ ρ' y) (hρm : Measurable ρ)
    (hρ'm : Measurable ρ') (hρi : Integrable ρ) (hρ'i : Integrable ρ') {R : ℝ}
    (hρR : ∀ y, ρ y ≤ R) (hρ'R : ∀ y, ρ' y ≤ R) (x : Pos d) :
    rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ y)) x -
        rieszField s (volume.withDensity fun y => ENNReal.ofReal (ρ' y)) x =
      ∫ w, (ρ (x - w) - ρ' (x - w)) • rieszForce s w := by
  rw [LaneA.rieszField_withDensity_eq_conv s hρ0 hρm x,
    LaneA.rieszField_withDensity_eq_conv s hρ'0 hρ'm x, convolution_def, convolution_def]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
  rw [← integral_sub
    (integrable_dens_smul_force hd hs hsd hρi
      (fun y => by rw [abs_of_nonneg (hρ0 y)]; exact hρR y) x)
    (integrable_dens_smul_force hd hs hsd hρ'i
      (fun y => by rw [abs_of_nonneg (hρ'0 y)]; exact hρ'R y) x)]
  simp only [sub_smul]

end KineticRiesz.Impl.LaneE.X5d
