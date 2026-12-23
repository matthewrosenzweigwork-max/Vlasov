module

public import KineticRiesz.Impl.LaneH.GibbsUltra.FillProduct
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillDomination
public import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra

open MeasureTheory Set Filter KineticRiesz.LaneH
open scoped ENNReal

variable {α β α' β' : Type*}
variable [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β']

theorem map_fillLaw_equiv (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (e : α ≃ᵐ α') (e' : β ≃ᵐ β') {T : α → β} {T' : α' → β'}
    (hT : Measurable T) (hT' : Measurable T') (h : T' ∘ e = e' ∘ T) :
    (fillLaw P T Q).map e = fillLaw (P.map e) T' (Q.map e) := by
  have hQ : (Q.map e).map T' = (Q.map T).map e' := by
    rw [Measure.map_map hT' e.measurable,Measure.map_map e'.measurable hT,h]
  have hP : (P.map e).map T' = (P.map T).map e' := by
    rw [Measure.map_map hT' e.measurable,Measure.map_map e'.measurable hT,h]
  have hRN := e'.measurableEmbedding.rnDeriv_map (Q.map T) (P.map T)
  have hRN' := ae_of_ae_map hT.aemeasurable hRN
  ext A hA
  rw [Measure.map_apply e.measurable hA,fillLaw,withDensity_apply _ (e.measurable hA),
    fillLaw,withDensity_apply _ hA,hQ,hP, setLIntegral_map (f := fun y =>
      ((Q.map T).map e').rnDeriv ((P.map T).map e') (T' y)) hA
    ((Measure.measurable_rnDeriv _ _).comp hT') e.measurable]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hRN'] with x hx
  have hx' : T' (e x) = e' (T x) := congrFun h x
  simpa only [hx'] using hx.symm

section Pi
variable {ι : Type*} [Fintype ι]
variable (p : ι → Prop) [DecidablePred p]

abbrev keep (x : ι → α) : Subtype p → α := fun i => x i

theorem fillLaw_pi_keep (P : Measure α) [IsProbabilityMeasure P] (Q : Measure (ι → α))
    [IsFiniteMeasure Q] {T : α → β} (hT : Measurable T)
    (hQ : Q ≪ Measure.pi (fun _ : ι => P)) :
    (fillLaw (Measure.pi (fun _ : ι => P)) (fun z i => T (z i)) Q).map (keep p) =
      fillLaw (Measure.pi (fun _ : Subtype p => P)) (fun z i => T (z i)) (Q.map (keep p)) := by
  let P₁ := Measure.pi (fun _ : Subtype p => P)
  let P₂ := Measure.pi (fun _ : {i // ¬p i} => P)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p
  let e' := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => β) p
  let D : (ι → α) → (ι → β) := fun z i => T (z i)
  let S : (Subtype p → α) → (Subtype p → β) := fun z i => T (z i)
  let R : ({i // ¬p i} → α) → ({i // ¬p i} → β) := fun z i => T (z i)
  let D' : ((Subtype p → α) × ({i // ¬p i} → α)) →
    ((Subtype p → β) × ({i // ¬p i} → β)) := fun z => (S z.1,R z.2)
  have hD : Measurable D := Measurable.of_eval fun i => hT.comp (measurable_pi_apply i)
  have hS : Measurable S := Measurable.of_eval fun i => hT.comp (measurable_pi_apply i)
  have hR : Measurable R := Measurable.of_eval fun i => hT.comp (measurable_pi_apply i)
  have hD' : Measurable D' := (hS.comp measurable_fst).prodMk (hR.comp measurable_snd)
  have he : (Measure.pi (fun _ : ι => P)).map e = P₁.prod P₂ :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => P) p).map_eq
  have he' : D' ∘ e = e' ∘ D := rfl
  have ha : (Q.map e).map D' ≪ (P₁.map S).prod (P₂.map R) := by
    rw [Measure.map_prod_map P₁ P₂ hS hR]
    have h := hQ.map e.measurable
    rw [he] at h
    exact h.map hD'
  have hFill := map_fillLaw_equiv (Measure.pi (fun _ : ι => P)) Q e e' hD hD' he'
  rw [he] at hFill
  have h := fillProduct_fst P₁ P₂ (Q.map e) hS hR ha
  have hmem : Prod.fst ∘ e = keep p := rfl
  rw [← hFill,Measure.map_map measurable_fst e.measurable,hmem,
    Measure.map_map measurable_fst e.measurable,hmem] at h
  exact h

/-- An observed part of a rounded law whose unrounded block marginal is
dominated by a multiple of the independent reference keeps that same
bound after filling. The hypothesis can apply to the submeasure on
distinct pairs, without a density bound on the dependent partners. -/
theorem fillLaw_pi_keep_le (P : Measure α) [IsProbabilityMeasure P] (Q : Measure (ι → α))
    [IsFiniteMeasure Q] {T : α → β} (hT : Measurable T)
    (hQ : Q ≪ Measure.pi (fun _ : ι => P))
    {C : ℝ≥0∞} (hC : Q.map (keep p) ≤ C • Measure.pi (fun _ : Subtype p => P)) :
    (fillLaw (Measure.pi (fun _ : ι => P)) (fun z i => T (z i)) Q).map (keep p) ≤
      C • Measure.pi (fun _ : Subtype p => P) := by
  rw [fillLaw_pi_keep p P Q hT hQ]
  exact fillLaw_le_smul (Measurable.of_eval (fun i => hT.comp (measurable_pi_apply i))) hC

end Pi
end KineticRiesz.Impl.LaneH.GibbsUltra
