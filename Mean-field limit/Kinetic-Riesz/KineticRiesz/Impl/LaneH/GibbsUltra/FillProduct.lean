module

public import KineticRiesz.LaneH.Observed
public import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory Set Filter KineticRiesz.LaneH
open scoped ENNReal

variable {α β γ δ : Type*}
variable [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

/-- Integrating out independent reference coordinates commutes with
a joint density tilt by subsequently integrating the likelihood. -/
theorem map_fst_prod_withDensity {P : Measure α} {R : Measure β}
    [SFinite P] [SFinite R] {w : α × β → ℝ≥0∞} (hw : Measurable w) :
    ((P.prod R).withDensity w).map Prod.fst = P.withDensity (fun x => ∫⁻ y, w (x,y) ∂R) := by
  ext A hA
  rw [Measure.map_apply measurable_fst (s := A) hA,withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA, ← lintegral_indicator (measurable_fst hA), ← lintegral_indicator hA,
    lintegral_prod _ (hw.indicator (measurable_fst hA)).aemeasurable]
  exact lintegral_congr fun x => by by_cases hx : x ∈ A <;> simp [Set.indicator, hx]

/-- For a product reference, filling commutes with taking the first
block marginal even when the actual joint law has dependence between blocks. -/
theorem fillProduct_fst (P : Measure α) (R : Measure β) (Q : Measure (α × β))
    [IsFiniteMeasure P] [IsFiniteMeasure R] [IsFiniteMeasure Q]
    {S : α → γ} {T : β → δ} (hS : Measurable S) (hT : Measurable T)
    (hQ : Q.map (fun z => (S z.1, T z.2)) ≪ (P.map S).prod (R.map T)) :
    (fillLaw (P.prod R) (fun z => (S z.1,T z.2)) Q).map Prod.fst =
      fillLaw P S (Q.map Prod.fst) := by
  let D : α × β → γ × δ := fun z => (S z.1,T z.2)
  let U : Measure γ := P.map S
  let V : Measure δ := R.map T
  let J := Q.map D
  let w : γ × δ → ℝ≥0∞ := J.rnDeriv (U.prod V)
  let b : γ → ℝ≥0∞ := fun x => ∫⁻ y, w (x,y) ∂V
  have hD : Measurable D := (hS.comp measurable_fst).prodMk (hT.comp measurable_snd)
  have hw : Measurable w := Measure.measurable_rnDeriv _ _
  have hb : Measurable b := hw.lintegral_prod_right'
  have hMap : (P.prod R).map D = U.prod V :=
    (Measure.map_prod_map P R hS hT).symm
  have hJ : (U.prod V).withDensity w = J :=
    Measure.withDensity_rnDeriv_eq _ _ hQ
  have hMarg : (Q.map Prod.fst).map S = U.withDensity b := by
    have he : (Q.map Prod.fst).map S = J.map Prod.fst := by
      rw [Measure.map_map hS measurable_fst,show J = Q.map D by rfl,Measure.map_map measurable_fst hD]
      rfl
    rw [he,← hJ]
    exact map_fst_prod_withDensity hw
  have hRN : (U.withDensity b).rnDeriv U =ᵐ[U] b := Measure.rnDeriv_withDensity U hb
  have hRN' : (fun x => ((U.withDensity b).rnDeriv U) (S x)) =ᵐ[P] fun x => b (S x) :=
    ae_of_ae_map hS.aemeasurable hRN
  change (fillLaw (P.prod R) D Q).map Prod.fst = _
  unfold fillLaw
  rw [hMap,hMarg]
  change ((P.prod R).withDensity (w ∘ D)).map Prod.fst = _
  rw [map_fst_prod_withDensity (hw.comp hD)]
  refine withDensity_congr_ae ?_
  filter_upwards [hRN'] with x hx
  rw [hx]
  change (∫⁻ y, w (S x,T y) ∂R) = ∫⁻ y, w (S x,y) ∂(R.map T)
  exact (lintegral_map (μ := R) (f := fun y => w (S x,y))
    (hw.comp (measurable_const.prodMk measurable_id)) hT).symm

end KineticRiesz.Impl.LaneH.GibbsUltra
