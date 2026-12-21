module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillRestoreProduct
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneH
open scoped ENNReal
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem fillLaw_same_measure (P : Measure α) [IsFiniteMeasure P] {T : α → β} (hT : Measurable T) :
    fillLaw P T P = P := by
  unfold fillLaw
  have he := ae_of_ae_map hT.aemeasurable (Measure.rnDeriv_self (P.map T))
  exact (withDensity_congr_ae he).trans withDensity_one

theorem pi_constant_ac (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQ : Q ≪ P) (n : ℕ) :
    Measure.pi (fun _ : Fin n => Q) ≪ Measure.pi (fun _ : Fin n => P) := by
  induction n with
  | zero =>
    have hh : (fun _ : Fin 0 => Q) = fun _ : Fin 0 => P := funext fun j => j.elim0
    rw [hh]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) 0
    have hq : (Measure.pi (fun _ : Fin (n+1) => Q)).map e =
        Q.prod (Measure.pi (fun _ : Fin n => Q)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => Q) 0).map_eq
    have hp : (Measure.pi (fun _ : Fin (n+1) => P)).map e =
        P.prod (Measure.pi (fun _ : Fin n => P)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) 0).map_eq
    have hh := hQ.prod ih
    rw [← hq,← hp] at hh
    have hE := hh.map e.symm.measurable
    rwa [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable,e.symm_comp_self,Measure.map_id,Measure.map_id] at hE

/-- The restoring product continues to be a product after the exact finite
observation fill, at every population size. -/
theorem fillLaw_pi_constant (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {T : α → β} (hT : Measurable T) (hQ : Q ≪ P) (n : ℕ) :
    fillLaw (Measure.pi (fun _ : Fin n => P)) (fun z i => T (z i)) (Measure.pi (fun _ : Fin n => Q)) =
      Measure.pi (fun _ : Fin n => fillLaw P T Q) := by
  have := isProbabilityMeasure_fillLaw hT (hQ.map hT)
  induction n with
  | zero =>
    have h1 : (fun _ : Fin 0 => Q) = fun _ : Fin 0 => P := funext fun j => j.elim0
    have h2 : (fun _ : Fin 0 => fillLaw P T Q) = fun _ : Fin 0 => P := funext fun j => j.elim0
    rw [h1,h2]
    have hD : Measurable (fun (z : Fin 0 → α) i => T (z i)) :=
      Measurable.of_eval fun i => hT.comp (measurable_pi_apply i)
    exact fillLaw_same_measure _ hD
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) 0
    let e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => β) 0
    let D := fun z : Fin (n+1) → α => fun i => T (z i)
    let S := fun z : Fin n → α => fun i => T (z i)
    let D' := fun z : α × (Fin n → α) => (T z.1,S z.2)
    have hD : Measurable D := Measurable.of_eval fun i => hT.comp (measurable_pi_apply i)
    have hS : Measurable S := Measurable.of_eval fun i => hT.comp (measurable_pi_apply i)
    have hD' : Measurable D' := (hT.comp measurable_fst).prodMk (hS.comp measurable_snd)
    have hE : D' ∘ e = e' ∘ D := rfl
    have hq : (Measure.pi (fun _ : Fin (n+1) => Q)).map e =
        Q.prod (Measure.pi (fun _ : Fin n => Q)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => Q) 0).map_eq
    have hp : (Measure.pi (fun _ : Fin (n+1) => P)).map e =
        P.prod (Measure.pi (fun _ : Fin n => P)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) 0).map_eq
    have hf : (Measure.pi (fun _ : Fin (n+1) => fillLaw P T Q)).map e =
        (fillLaw P T Q).prod (Measure.pi (fun _ : Fin n => fillLaw P T Q)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => fillLaw P T Q) 0).map_eq
    apply e.measurableEmbedding.map_injective
    change (fillLaw _ D _).map e = _
    rw [map_fillLaw_equiv _ _ e e' hD hD' hE,hq,hp,hf,fillLaw_product_exact _ _ _ _ hT hS
      (hQ.map hT) ((pi_constant_ac P Q hQ n).map hS),ih]

end KineticRiesz.Impl.LaneH.GibbsUltra
