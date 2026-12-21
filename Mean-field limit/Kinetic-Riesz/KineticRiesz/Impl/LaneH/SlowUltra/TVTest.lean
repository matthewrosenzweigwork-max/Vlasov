module
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointStrong
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.ConditionalProbability

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]

theorem bounded_integral_etvDist (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : X → ℝ} (hfm : Measurable f) {M : ℝ} (_hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M) :
    |(∫ x, f x ∂P) - ∫ x, f x ∂Q| ≤ M*(etvDist P Q).toReal := by
  have hP : P.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]
    exact (integrable_const M).mono' hfm.aestronglyMeasurable (ae_of_all _ hf)
  have hQ : Q.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]
    exact (integrable_const M).mono' hfm.aestronglyMeasurable (ae_of_all _ hf)
  have hS : IsFiniteMeasure (P.toSignedMeasure-Q.toSignedMeasure).variation := by
    have hD : (P.toSignedMeasure-Q.toSignedMeasure).variation ≤ P+Q := by
      rw [sub_eq_add_neg]
      simpa only [VectorMeasure.variation_neg,Measure.variation_toSignedMeasure] using
        (VectorMeasure.variation_add_le (μ := P.toSignedMeasure) (ν := -Q.toSignedMeasure))
    exact isFiniteMeasure_of_le _ hD
  have heq : (∫ᵛ x, f x ∂<•(P.toSignedMeasure-Q.toSignedMeasure)) =
      (∫ x, f x ∂P) - ∫ x, f x ∂Q := by
    rw [VectorMeasure.integral_sub_vectorMeasure hP hQ,VectorMeasure.integral_toSignedMeasure,
      VectorMeasure.integral_toSignedMeasure]
  rw [← Real.norm_eq_abs,← heq,etvDist_eq_etvDist_toSignedMeasure,VectorMeasure.etvDist]
  have hB : ‖((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip)‖ = 1 := by
    rw [ContinuousLinearMap.opNorm_flip,ContinuousLinearMap.opNorm_lsmul]
  simpa only [hB,mul_one,measureReal_def] using
    (VectorMeasure.norm_integral_le_of_norm_le_const
      (μ := P.toSignedMeasure-Q.toSignedMeasure) (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
      (ae_of_all _ hf))

theorem conditional_expectation_bounded_error (P : Measure X) [IsProbabilityMeasure P]
    {G : Set X} (hG : MeasurableSet G) (hp : P G ≠ 0)
    {f : X → ℝ} (hfm : Measurable f) {M : ℝ} (_hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M) :
    |(∫ x, f x ∂ProbabilityTheory.cond P G) - ∫ x, f x ∂P| ≤ 2*M*(1-P.real G) := by
  let R := ProbabilityTheory.cond P G
  have hR : IsProbabilityMeasure R := ProbabilityTheory.cond_isProbabilityMeasure hp
  have hI : Integrable f P := (integrable_const M).mono' hfm.aestronglyMeasurable (ae_of_all _ hf)
  have hC : Integrable f R := (integrable_const M).mono' hfm.aestronglyMeasurable (ae_of_all _ hf)
  have hRc : P G • R = P.restrict G := by
    unfold R ProbabilityTheory.cond
    rw [smul_smul,ENNReal.mul_inv_cancel hp (measure_ne_top _ _),one_smul]
  have he : (∫ x in G, f x ∂P) = P.real G * ∫ x, f x ∂R := by
    rw [← hRc,integral_smul_measure,smul_eq_mul,measureReal_def]
  have hp1 : P.real G ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans_eq measure_univ)
  have hC' : |∫ x, f x ∂R| ≤ M := by
    simpa [Real.norm_eq_abs,probReal_univ] using
       norm_integral_le_of_norm_le_const (μ := R) (ae_of_all _ hf)
  have hPc : |∫ x in Gᶜ, f x ∂P| ≤ M*(1-P.real G) := by
    have hk := norm_setIntegral_le_of_norm_le_const_ae' (μ := P) (s := Gᶜ)
      (C := M) (measure_lt_top P _) (ae_of_all _ fun x _ => hf x)
    rw [measureReal_compl hG] at hk
    simpa only [Real.norm_eq_abs,probReal_univ] using hk
  rw [← integral_add_compl hG hI,he]
  have hf' : (∫ x, f x ∂R) - (P.real G * (∫ x, f x ∂R) + ∫ x in Gᶜ, f x ∂P) =
      (1-P.real G)*(∫ x, f x ∂R) - ∫ x in Gᶜ, f x ∂P := by ring
  rw [hf']
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hp1)]
  nlinarith [mul_le_mul_of_nonneg_left hC' (sub_nonneg.mpr hp1)]

end KineticRiesz.Impl.LaneH.SlowUltra
