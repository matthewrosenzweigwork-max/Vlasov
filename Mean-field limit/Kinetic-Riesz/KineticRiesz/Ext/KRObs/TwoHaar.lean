module
public import KineticRiesz.Ext.KRObs.Array
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs
open KineticRiesz KineticRiesz.LaneH
variable {d : ℕ}

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]

theorem haar_two (he : finrank ℝ E = finrank ℝ F) (k : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : F → E) (s : Set F), LipschitzOnWith k g s →
      μ (g '' s) ≤ ENNReal.ofReal C * ν s := by
  let e : Measure E := μH[finrank ℝ E]
  let f : Measure F := μH[finrank ℝ F]
  have : e.IsAddHaarMeasure := by unfold e; infer_instance
  have : f.IsAddHaarMeasure := by unfold f; infer_instance
  let a := Measure.addHaarScalarFactor μ e
  let b := Measure.addHaarScalarFactor f ν
  let c := a * (k^finrank ℝ F * b)
  refine ⟨(c:ℝ)+1,by positivity,?_⟩
  intro g s h
  have hh : e (g '' s) ≤ (k:ℝ≥0∞)^finrank ℝ F * f s := by
    unfold e f
    rw [he,← ENNReal.rpow_natCast]
    exact h.hausdorffMeasure_image_le (by positivity)
  have he' : μ (g '' s) = (a:ℝ≥0∞) * e (g '' s) := by
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ e]
    rfl
  have hf' : f s = (b:ℝ≥0∞) * ν s := by
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul f ν]
    rfl
  rw [he']
  rw [hf'] at hh
  calc
    _ ≤ (a:ℝ≥0∞) * ((k:ℝ≥0∞)^finrank ℝ F * ((b:ℝ≥0∞) * ν s)) := by gcongr
    _ = ENNReal.ofReal (c:ℝ) * ν s := by simp only [ENNReal.ofReal_coe_nnreal,c,
      ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]
    _ ≤ _ := by gcongr; linarith

end KRObs
