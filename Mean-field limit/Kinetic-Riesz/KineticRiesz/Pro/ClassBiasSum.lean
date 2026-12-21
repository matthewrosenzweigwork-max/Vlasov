module
public import KineticRiesz.Pro.ClassSchurTwo
public import KineticRiesz.Pro.ClassTripleBase
public import KineticRiesz.Impl.LaneB.LemStatsD1
public import KineticRiesz.Pro.ClassOrder
/-! The two bias errors in eq:expand. Conditional independence removes cross terms along each row. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneB.LemStats
open Triple
variable {d n : ℕ} {E : Type*} [MeasurableSpace E]

theorem bias_sum_bound (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (I : Finset (Fin n)) (f : Fin n → (Fin n → E) → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ i ∈ I, Measurable (f i))
    (hdep : ∀ i ∈ I, ∀ z z' : Fin n → E, z i = z' i → (∀ l ∉ I, z l = z' l) → f i z = f i z')
    (hcent : ∀ i ∈ I, ∀ᵐ z ∂Measure.pi μ,
      Integrable (fun x => f i (Function.update z i x)) (μ i) ∧
        ∫ x, f i (Function.update z i x) ∂μ i = 0)
    (hl : ∀ i ∈ I, eLpNorm (f i) 2 (Measure.pi μ) ≤ ENNReal.ofReal A) :
    ∫⁻ z, ‖∑ i ∈ I, f i z‖ₑ ∂Measure.pi μ ≤ ENNReal.ofReal (2 * Real.sqrt n * A) := by
  have hms := Finset.measurable_fun_sum I hm
  have h1 := eLpNorm_le_eLpNorm_of_exponent_le (μ := Measure.pi μ)
    (f := fun z => ∑ i ∈ I, f i z) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [eLpNorm_one_eq_lintegral_enorm hms.aestronglyMeasurable] at h1
  refine h1.trans (lp_two_of_sq hms ?_)
  have h := cond_singlemoment μ I f 2 (by norm_num) le_rfl
    (fun i hi => (hm i hi).aestronglyMeasurable) hdep hcent
  simp only [ENNReal.rpow_two] at h
  have h2 (i) (hi : i ∈ I) : ∫⁻ z, ‖f i z‖ₑ ^ 2 ∂Measure.pi μ ≤ (ENNReal.ofReal A)^2 := by
    rw [lp_two_sq (hm i hi).aestronglyMeasurable]
    exact pow_le_pow_left' (hl i hi) 2
  refine h.trans (mul_le_mul_right ((Finset.sum_le_sum h2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity))) _ |>.trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),mul_pow,mul_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  simp [mul_assoc]

theorem bias_single (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (g : Fin n → E → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ i, Measurable (g i))
    (hc : ∀ i, ∫ y, g i y ∂μ i = 0)
    (hb : ∀ i, ∀ᵐ y ∂μ i, |g i y| ≤ A) :
    ∫⁻ z, ‖∑ i, g i (z i)‖ₑ ∂Measure.pi μ ≤ ENNReal.ofReal (2 * Real.sqrt n * A) := by
  have hi (i) : Integrable (g i) (μ i) :=
    (integrable_const A).mono' (hm i).aestronglyMeasurable
      ((hb i).mono fun _ hy => Real.norm_eq_abs _ |>.trans_le hy)
  refine bias_sum_bound μ Finset.univ (fun i z => g i (z i)) hA
    (fun i _ => (hm i).comp (measurable_pi_apply i)) (fun i _ z z' he _ => by rw [he])
    (fun i _ => Eventually.of_forall fun z => by simp only [Function.update_self]; exact ⟨hi i,hc i⟩) ?_
  intro i _
  refine (eLpNorm_comp_measurePreserving (p := 2) (hm i).aestronglyMeasurable
    (measurePreserving_eval μ i)).trans_le ?_
  simpa using eLpNorm_le_of_ae_bound (p := 2) (μ := μ i) (f := g i) (C := A)
    (hm i).aestronglyMeasurable ((hb i).mono fun _ hy => Real.norm_eq_abs _ |>.trans_le hy)

#print axioms bias_single
