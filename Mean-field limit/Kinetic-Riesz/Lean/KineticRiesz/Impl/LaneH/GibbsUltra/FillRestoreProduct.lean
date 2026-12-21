module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillInitial
public import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open scoped ENNReal
variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

theorem withDensity_product_mul (P : Measure α) (Q : Measure β)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {v : α → ℝ≥0∞} {w : β → ℝ≥0∞}
    (hv : Measurable v) (hw : Measurable w) [IsFiniteMeasure (P.withDensity v)]
    [IsFiniteMeasure (Q.withDensity w)] :
    (P.prod Q).withDensity (fun z => v z.1 * w z.2) = (P.withDensity v).prod (Q.withDensity w) := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [withDensity_apply _ (hs.prod ht),← Measure.prod_restrict,withDensity_apply _ hs,withDensity_apply _ ht]
  exact lintegral_prod_mul hv.aemeasurable hw.aemeasurable

/-- Independent correcting labels stay independent when filled against a
product reference. This preserves the restoring measure's one-label bound. -/
theorem fillLaw_product_exact (P : Measure α) (Q : Measure β) (U : Measure α) (V : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    {S : α → γ} {T : β → δ} (hS : Measurable S) (hT : Measurable T)
    (hU : U.map S ≪ P.map S) (hV : V.map T ≪ Q.map T) :
    fillLaw (P.prod Q) (fun z => (S z.1,T z.2)) (U.prod V) =
      (fillLaw P S U).prod (fillLaw Q T V) := by
  let p := P.map S
  let q := Q.map T
  let u := U.map S
  let v := V.map T
  let a := u.rnDeriv p
  let b := v.rnDeriv q
  have ha : Measurable a := Measure.measurable_rnDeriv _ _
  have hb : Measurable b := Measure.measurable_rnDeriv _ _
  have hp : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 ‹_›
  have hq : IsProbabilityMeasure q := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 ‹_›
  have hu : IsProbabilityMeasure u := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 ‹_›
  have hv : IsProbabilityMeasure v := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 ‹_›
  have hu' : p.withDensity a = u := Measure.withDensity_rnDeriv_eq _ _ hU
  have hv' : q.withDensity b = v := Measure.withDensity_rnDeriv_eq _ _ hV
  have : IsFiniteMeasure (p.withDensity a) := by rw [hu']; infer_instance
  have : IsFiniteMeasure (q.withDensity b) := by rw [hv']; infer_instance
  have he := withDensity_product_mul p q ha hb
  rw [hu',hv'] at he
  let D := fun z : α × β => (S z.1,T z.2)
  have hD : Measurable D := (hS.comp measurable_fst).prodMk (hT.comp measurable_snd)
  have hPr : (P.prod Q).map D = p.prod q := (Measure.map_prod_map P Q hS hT).symm
  have hQr : (U.prod V).map D = u.prod v := (Measure.map_prod_map U V hS hT).symm
  have hA : (u.prod v).rnDeriv (p.prod q) =ᵐ[p.prod q] fun z => a z.1 * b z.2 := by
    rw [← he]
    exact Measure.rnDeriv_withDensity _ ((ha.comp measurable_fst).mul (hb.comp measurable_snd))
  change ((P.prod Q).withDensity (fun z => ((U.prod V).map D).rnDeriv ((P.prod Q).map D) (D z))) = _
  rw [hPr,hQr]
  have hA' : (fun z => (u.prod v).rnDeriv (p.prod q) (D z)) =ᵐ[P.prod Q]
      fun z => a (S z.1) * b (T z.2) := by
    have hh := ae_of_ae_map hD.aemeasurable (hPr.symm ▸ hA)
    rw [hPr] at hh
    exact hh
  have h1 : IsProbabilityMeasure (P.withDensity (a ∘ S)) := isProbabilityMeasure_fillLaw hS hU
  have h2 : IsProbabilityMeasure (Q.withDensity (b ∘ T)) := isProbabilityMeasure_fillLaw hT hV
  have hr := withDensity_product_mul P Q (ha.comp hS) (hb.comp hT)
  exact (withDensity_congr_ae hA').trans hr

end KineticRiesz.Impl.LaneH.GibbsUltra
