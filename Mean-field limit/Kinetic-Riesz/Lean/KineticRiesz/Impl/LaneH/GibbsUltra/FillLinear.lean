module

public import KineticRiesz.Impl.LaneH.GibbsUltra.FillPosition

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory KineticRiesz KineticRiesz.LaneH Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Correction and main terms fill linearly against the same reference.
No absolute-continuity assumptions on the unobserved part. -/
theorem fillLaw_add (P Q R : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R]
    {T : α → β} (hT : Measurable T) :
    fillLaw P T (Q+R) = fillLaw P T Q + fillLaw P T R := by
  let q := fun x => (Q.map T).rnDeriv (P.map T) (T x)
  let r := fun x => (R.map T).rnDeriv (P.map T) (T x)
  unfold fillLaw
  rw [Measure.map_add _ _ hT]
  have he : (fun x => (Q.map T + R.map T).rnDeriv (P.map T) (T x)) =ᵐ[P] q + r :=
    ae_of_ae_map hT.aemeasurable (Measure.rnDeriv_add _ _ _)
  exact (withDensity_congr_ae he).trans (withDensity_add_left ((Measure.measurable_rnDeriv _ _).comp hT) r)

theorem fillLaw_smul (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {T : α → β} (hT : Measurable T) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    fillLaw P T (c • Q) = c • fillLaw P T Q := by
  have he := Measure.rnDeriv_smul_left_of_ne_top (Q.map T) (P.map T) hc
  have h : (fun x => (c • Q.map T).rnDeriv (P.map T) (T x)) =ᵐ[P]
      fun x => c * (Q.map T).rnDeriv (P.map T) (T x) :=
    ae_of_ae_map hT.aemeasurable he
  unfold fillLaw
  rw [Measure.map_smul c hT.aemeasurable,withDensity_congr_ae h]
  let ρ : α → ℝ≥0∞ := fun x => (Q.map T).rnDeriv (P.map T) (T x)
  have hm : Measurable ρ := (Measure.measurable_rnDeriv (Q.map T) (P.map T)).comp hT
  change P.withDensity (fun x => c * ρ x) = c • P.withDensity ρ
  have hρ : (fun x => c * ρ x) = c • ρ := by
    funext x
    rw [Pi.smul_apply,smul_eq_mul]
  rw [hρ]
  exact withDensity_smul c hm

/-- Raw L¹ continuity of the filled likelihood is exactly the observed
likelihood continuity, with no differentiability of the observation. -/
theorem fill_likelihood_L1_eq (P Q R : Measure α) {T : α → β} (hT : Measurable T) :
    (∫ x, |((Q.map T).rnDeriv (P.map T) (T x)).toReal -
      ((R.map T).rnDeriv (P.map T) (T x)).toReal| ∂P) =
    ∫ y, |((Q.map T).rnDeriv (P.map T) y).toReal -
      ((R.map T).rnDeriv (P.map T) y).toReal| ∂(P.map T) := by
  have hq := (Measure.measurable_rnDeriv (Q.map T) (P.map T)).ennreal_toReal
  have hr := (Measure.measurable_rnDeriv (R.map T) (P.map T)).ennreal_toReal
  exact (integral_map hT.aemeasurable ((continuous_abs.measurable.comp (hq.sub hr)).aestronglyMeasurable)).symm

/-- The deterministic truncation used when shrinking the smoothing radius.
Uniform finite density bounds are sufficient to transfer unbounded, but
integrable, interaction weights; they need not be uniform in N. -/
theorem weighted_l1_truncation {P : Measure α} {V r : α → ℝ}
    (hmV : Measurable V) (hV : Integrable V P) (hr : Integrable r P)
    {M L : ℝ} (_hM : 0 ≤ M) (hL : 0 ≤ L) (hR : ∀ᵐ z ∂P, |r z| ≤ M) :
    ∫ z, |V z * r z| ∂P ≤ L * (∫ z, |r z| ∂P) +
      M * ∫ z in {x | L < |V x|}, |V z| ∂P := by
  let E := {x | L < |V x|}
  have he : MeasurableSet E := measurableSet_lt measurable_const (continuous_abs.measurable.comp hmV)
  have hm : Integrable (fun z => |V z * r z|) P := by
    refine (hV.abs.mul_const M).mono' (continuous_abs.comp_aestronglyMeasurable (hV.aestronglyMeasurable.mul hr.aestronglyMeasurable)) ?_
    filter_upwards [hR] with z hz
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have h1 : Integrable (fun z => L * |r z|) P := hr.abs.const_mul L
  have h2 : Integrable (fun z => M * E.indicator (fun y => |V y|) z) P := (hV.abs.indicator he).const_mul M
  have hh := integral_mono_ae hm (h1.add h2) (by
    filter_upwards [hR] with z hz
    change |V z * r z| ≤ L * |r z| + M * E.indicator (fun y => |V y|) z
    rw [abs_mul]
    by_cases h : z ∈ E
    · rw [indicator_of_mem h]
      nlinarith only [mul_le_mul_of_nonneg_left hz (abs_nonneg (V z)),
        mul_nonneg hL (abs_nonneg (r z))]
    · rw [indicator_of_notMem h,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (abs_nonneg _))
  change (∫ z, |V z * r z| ∂P) ≤ (∫ z, L * |r z| + M * E.indicator (fun y => |V y|) z ∂P) at hh
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul,integral_indicator he] at hh
  exact hh

end KineticRiesz.Impl.LaneH.GibbsUltra
