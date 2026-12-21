module
public import KineticRiesz.Ext.KRObs.Volume
public import KineticRiesz.LaneG.FailureRestore
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs

open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {w : E → ℝ≥0∞}
  {U V : E → E} {c : ℝ≥0∞}

theorem mass_scaled {s : Set E} (hw : Measurable w)
    (hs : MeasurableSet s) (hV : Measurable V) (hV' : μ.map V = c • μ) :
    (μ.withDensity (w ∘ V)) (V ⁻¹' s) = c * μ.withDensity w s := by
  rw [withDensity_apply _ (hV hs),withDensity_apply _ hs]
  simp only [Function.comp_apply]
  rw [←setLIntegral_map hs hw hV,hV',
    Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]

theorem scaled_change {s t : Set E} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hw : Measurable w) (hU : Measurable U) (hV : Measurable V)
    (hV' : μ.map V = c • μ) (h₀ : c ≠ 0) (h₁ : c ≠ ⊤)
    (hUV : Function.LeftInverse U V) (hVU : Function.LeftInverse V U)
    {k : ℝ≥0} {A : ℝ≥0∞} {f : E → E} (hf : Measurable f)
    (hin : MapsTo f s t)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (U x) (U y) ≤ (k:ℝ) * dist (U (f x)) (U (f y)))
    (hW : ∀ x ∈ s, w x ≤ A * w (f x)) :
    μ.withDensity w s ≤ A * (k : ℝ≥0∞) ^ finrank ℝ E * μ.withDensity w t := by
  let g := U ∘ f ∘ V
  have hg : ∀ x, V (g x) = f (V x) := fun x => hVU _
  have H : MapsTo g (V ⁻¹' s) (V ⁻¹' t) := by
    intro x hx
    exact show V (g x) ∈ t from (hg x).symm ▸ hin hx
  apply (ENNReal.mul_le_mul_iff_right h₀ h₁).mp
  rw [mul_left_comm c (A * _),← mass_scaled μ hw hs hV hV',← mass_scaled μ hw ht hV hV']
  apply weighted_change μ (hV hs) (hV ht) (hw.comp hV) (hU.comp (hf.comp hV)) H
  · intro x hx y hy
    simpa only [hUV _, Function.comp_apply] using h (V x) hx (V y) hy
  · intro x hx
    simpa only [Function.comp_apply,hVU _] using hW (V x) hx

theorem pi_density {α : Type*} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν]
    {ρ : α → ℝ≥0∞} (hm : Measurable ρ) [SigmaFinite (ν.withDensity ρ)] (n : ℕ) :
    Measure.pi (fun _ : Fin n => ν.withDensity ρ) =
      (Measure.pi fun _ : Fin n => ν).withDensity fun Z => ∏ i, ρ (Z i) := by
  refine Measure.pi_eq (μ := fun _ : Fin n => ν.withDensity ρ) fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi]
  rw [lintegral_pi_prod n _ (fun _ x => ρ x) fun _ => hm]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hS i)).symm
end KRObs
