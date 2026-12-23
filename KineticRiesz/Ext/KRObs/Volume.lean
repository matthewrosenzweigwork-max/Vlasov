module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal NNReal
namespace KRObs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {k : ℝ≥0} {s : Set E} {f : E → E}

theorem haar_image (h : LipschitzOnWith k f s) :
    μ (f '' s) ≤ (k : ℝ≥0∞) ^ finrank ℝ E * μ s := by
  have h' := h.hausdorffMeasure_image_le (d := (finrank ℝ E : ℝ)) (by positivity)
  rw [ENNReal.rpow_natCast] at h'
  rw [Measure.isAddLeftInvariant_eq_smul μ (μH[finrank ℝ E] : Measure E)]
  rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_right h' _

theorem haar_preimage (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ (k:ℝ) * dist (f x) (f y)) :
    μ s ≤ (k : ℝ≥0∞) ^ finrank ℝ E * μ (f '' s) := by
  have hi : InjOn f s := by
    intro x hx y hy hxy
    have h' := h _ hx _ hy
    simpa [hxy] using h'
  have inv := hi.leftInvOn_invFunOn
  have L : LipschitzOnWith k (Function.invFunOn f s) (f '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [inv hx, inv hy]
    exact h _ hx _ hy
  refine le_trans (measure_mono ?_) (haar_image μ L)
  exact fun x hx => ⟨f x, ⟨x,hx,rfl⟩, inv hx⟩

theorem weighted_change {t : Set E} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {w v : E → ℝ≥0∞} {A : ℝ≥0∞} (hv : Measurable v) (hf : Measurable f)
    (hin : MapsTo f s t)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ (k:ℝ) * dist (f x) (f y))
    (hw : ∀ x ∈ s, w x ≤ A * v (f x)) :
    (μ.withDensity w) s ≤ A * (k : ℝ≥0∞) ^ finrank ℝ E * (μ.withDensity v) t := by
  have hb : (μ.restrict s).map f ≤ ((k : ℝ≥0∞) ^ finrank ℝ E) • μ.restrict t := by
    refine Measure.le_iff.mpr ?_
    intro B hB
    rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB), Measure.smul_apply,
      smul_eq_mul, Measure.restrict_apply hB]
    refine (haar_preimage μ (s := f ⁻¹' B ∩ s) (f := f)
      (fun x hx y hy => h x hx.2 y hy.2)).trans ?_
    gcongr
    exact fun _ ⟨x,hx,he⟩ => he ▸ ⟨hx.1,hin hx.2⟩
  rw [withDensity_apply _ hs, withDensity_apply _ ht]
  calc
    _ ≤ ∫⁻ x in s, A * v (f x) ∂μ := lintegral_mono_ae ((ae_restrict_mem hs).mono hw)
    _ = A * ∫⁻ y, v y ∂((μ.restrict s).map f) := by
      rw [lintegral_const_mul _ (f := fun x => v (f x)) (hv.comp hf), lintegral_map hv hf]
    _ ≤ A * ∫⁻ y, v y ∂(((k : ℝ≥0∞) ^ finrank ℝ E) • μ.restrict t) := by
      gcongr
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul, mul_assoc]
end KRObs
