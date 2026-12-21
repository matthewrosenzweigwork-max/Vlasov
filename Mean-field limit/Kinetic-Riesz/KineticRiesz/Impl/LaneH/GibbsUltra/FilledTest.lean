module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillInitial
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open scoped ENNReal
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Conditional expectation of the filled-law cost, expressed on the original
record. This is an ordinary fixed test of the pre-observation configuration. -/
def filledTest (P : Measure α) (T : α → β) (V : α → ℝ≥0∞) (z : α) : ℝ≥0∞ :=
  ((P.withDensity V).map T).rnDeriv (P.map T) (T z)

theorem measurable_filledTest (P : Measure α) {T : α → β} (hT : Measurable T) (V : α → ℝ≥0∞) :
    Measurable (filledTest P T V) := (Measure.measurable_rnDeriv _ _).comp hT

theorem lintegral_filledTest (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {T : α → β} (hT : Measurable T) (hAc : Q.map T ≪ P.map T) {V : α → ℝ≥0∞} (hV : Measurable V) (hVf : (∫⁻ x, V x ∂P) ≠ ∞) :
    (∫⁻ z, V z ∂(fillLaw P T Q)) = ∫⁻ z, filledTest P T V z ∂Q := by
  let PP := P.map T
  let QQ := Q.map T
  let W := (P.withDensity V).map T
  have hVF : IsFiniteMeasure (P.withDensity V) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hVf.lt_top⟩
  have hW : IsFiniteMeasure W := Measure.isFiniteMeasure_map _ _
  have hm := Measure.measurable_rnDeriv QQ PP
  have hmV := Measure.measurable_rnDeriv W PP
  have hw : W ≪ PP := (withDensity_absolutelyContinuous P V).map hT
  have hr : Measurable (fun a : α => QQ.rnDeriv PP (T a)) := hm.comp hT
  change (∫⁻ a, V a ∂P.withDensity (fun a => QQ.rnDeriv PP (T a))) =
    ∫⁻ a, W.rnDeriv PP (T a) ∂Q
  calc
    _ = ∫⁻ a, QQ.rnDeriv PP (T a) * V a ∂P := lintegral_withDensity_eq_lintegral_mul P hr hV
    _ = ∫⁻ a, V a * QQ.rnDeriv PP (T a) ∂P := by simp only [mul_comm]
    _ = ∫⁻ a, QQ.rnDeriv PP (T a) ∂P.withDensity V :=
      (lintegral_withDensity_eq_lintegral_mul P hV hr).symm
    _ = ∫⁻ y, QQ.rnDeriv PP y ∂W := (lintegral_map hm hT).symm
    _ = ∫⁻ y, W.rnDeriv PP y * QQ.rnDeriv PP y ∂PP := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq W PP hw]
      rw [lintegral_withDensity_eq_lintegral_mul PP hmV hm]
      rfl
    _ = ∫⁻ y, QQ.rnDeriv PP y * W.rnDeriv PP y ∂PP := by simp only [mul_comm]
    _ = ∫⁻ y, W.rnDeriv PP y ∂QQ := by
      conv_rhs => rw [← Measure.withDensity_rnDeriv_eq QQ PP hAc]
      rw [lintegral_withDensity_eq_lintegral_mul PP hm hmV]
      rfl
    _ = _ := lintegral_map hmV hT

theorem filledTest_integrable (P : Measure α) [IsFiniteMeasure P]
    {T : α → β} (hT : Measurable T) {V : α → ℝ≥0∞} (hVf : (∫⁻ x, V x ∂P) ≠ ∞) :
    Integrable (fun z => (filledTest P T V z).toReal) P ∧
      (∀ᵐ z ∂P, filledTest P T V z < ∞) := by
  have : IsFiniteMeasure (P.withDensity V) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hVf.lt_top⟩
  have : IsFiniteMeasure ((P.withDensity V).map T) := Measure.isFiniteMeasure_map _ _
  have hp := Measure.rnDeriv_lt_top ((P.withDensity V).map T) (P.map T)
  have hμ := ae_of_ae_map hT.aemeasurable hp
  refine ⟨?_,hμ⟩
  have hm := measurable_filledTest P hT V
  refine ⟨hm.ennreal_toReal.aestronglyMeasurable,?_⟩
  apply hasFiniteIntegral_toReal_of_lintegral_ne_top
  rw [show (∫⁻ z, filledTest P T V z ∂P) =
    ∫⁻ y, ((P.withDensity V).map T).rnDeriv (P.map T) y ∂(P.map T) from
      (lintegral_map (Measure.measurable_rnDeriv _ _) hT).symm]
  exact (Measure.lintegral_rnDeriv_lt_top _ _).ne

end KineticRiesz.Impl.LaneH.GibbsUltra
