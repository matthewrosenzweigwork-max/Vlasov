module
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillBlock
public import KineticRiesz.Impl.LaneH.GibbsUltra.FillLinear
public import KineticRiesz.Impl.LaneG.FailEntLabelMix
public import KineticRiesz.LaneE.ProdLaw
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Set KineticRiesz KineticRiesz.LaneH KineticRiesz.LaneF
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

section Abstract
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem fillLaw_zero (P : Measure α) {T : α → β} (hT : Measurable T) :
    fillLaw P T (0 : Measure α) = 0 := by
  unfold fillLaw
  rw [Measure.map_zero]
  have h := ae_of_ae_map hT.aemeasurable (Measure.rnDeriv_zero (P.map T))
  calc
    _ = P.withDensity (0 : α → ℝ≥0∞) := withDensity_congr_ae h
    _ = _ := withDensity_zero

theorem fillLaw_finset_sum (P : Measure α) [IsFiniteMeasure P] {ι : Type*}
    (s : Finset ι) (Q : ι → Measure α) (hQ : ∀ i, IsFiniteMeasure (Q i))
    {T : α → β} (hT : Measurable T) :
    fillLaw P T (∑ i ∈ s, Q i) = ∑ i ∈ s, fillLaw P T (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,fillLaw_zero P hT]
  | insert i s hi ih =>
    have : IsFiniteMeasure (∑ j ∈ s, Q j) := ⟨by
      rw [Measure.coe_finsetSum,Finset.sum_apply,ENNReal.sum_lt_top]
      intro j _
      let _ := hQ j
      exact measure_lt_top _ _⟩
    have := hQ i
    rw [Finset.sum_insert hi,Finset.sum_insert hi,fillLaw_add P _ _ hT,ih]

/-- Marginalizing to any *ordered list of distinct labels* commutes with filling
from a product law. The order in the label list need not be increasing. -/
theorem fillLaw_pi_labels {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] (Q : Measure (ι → α)) [IsFiniteMeasure Q]
    {T : α → β} (hT : Measurable T) (hQ : Q ≪ Measure.pi (fun _ : ι => P))
    (f : κ → ι) (hf : Function.Injective f) :
    (fillLaw (Measure.pi (fun _ : ι => P)) (fun z i => T (z i)) Q).map (fun z i => z (f i)) =
      fillLaw (Measure.pi (fun _ : κ => P)) (fun z i => T (z i)) (Q.map (fun z i => z (f i))) := by
  classical
  let p := fun i => i ∈ range f
  let e : (Subtype p → α) ≃ᵐ (κ → α) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Subtype p => α) (Equiv.ofInjective f hf)).symm
  let e' : (Subtype p → β) ≃ᵐ (κ → β) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Subtype p => β) (Equiv.ofInjective f hf)).symm
  let V := fun z : Subtype p → α => fun i => T (z i)
  let V' := fun z : κ → α => fun i => T (z i)
  have hPos : (Measure.pi (fun _ : Subtype p => P)).map e = Measure.pi (fun _ : κ => P) :=
    (measurePreserving_piCongrLeft (fun _ : Subtype p => P) (Equiv.ofInjective f hf)).symm.map_eq
  have hh : V' ∘ e = e' ∘ V := rfl
  have hKeep : e ∘ keep (α := α) p = fun z i => z (f i) := rfl
  rw [← hKeep,← Measure.map_map e.measurable (Measurable.of_eval fun _ => measurable_pi_apply _)]
  rw [fillLaw_pi_keep p P Q hT hQ]
  have hV : Measurable V := Measurable.of_eval fun _ => hT.comp (measurable_pi_apply _)
  have hV' : Measurable V' := Measurable.of_eval fun _ => hT.comp (measurable_pi_apply _)
  rw [map_fillLaw_equiv _ _ e e' hV hV' hh,Measure.map_map e.measurable
    (Measurable.of_eval fun _ => measurable_pi_apply _)]
  congr 1
  convert hPos using 3

end Abstract

variable {d N k : ℕ}
variable {T : Phase d → Phase d}

theorem margLE_fillLaw (hk : k ≤ N) (hT : Measurable T) {f : Phase d → ℝ}
    (hf : IsProbDensity f) (Q : Measure (Config d N)) [IsFiniteMeasure Q]
    (hQ : Q ≪ prodLaw f N) :
    margLE k hk (fillLaw (prodLaw f N) (fun Z i => T (Z i)) Q) =
       fillLaw (prodLaw f k) (fun Z i => T (Z i)) (margLE k hk Q) := by
  have := LaneE.densMeas_isProbabilityMeasure hf
  exact fillLaw_pi_labels (densMeas f) Q hT hQ (Fin.castLE hk) (Fin.castLE_injective hk)

/-- Raw finite sampling of label patterns. Taking a predicate on permutations
before specializing it to distinct pair groups preserves the event split. -/
theorem fillLaw_label_average {f : Phase d → ℝ} (hf : IsProbDensity f) (hT : Measurable T)
    (hk : k ≤ N) (Q : Measure (Config d N)) [IsFiniteMeasure Q] (hQ : Q ≪ prodLaw f N)
    (S : Finset (Equiv.Perm (Fin N))) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    fillLaw (prodLaw f k) (fun Z i => T (Z i))
      (c • ∑ σ ∈ S, Q.map (fun Z i => Z (σ (Fin.castLE hk i)))) =
      c • ∑ σ ∈ S, (fillLaw (prodLaw f N) (fun Z i => T (Z i)) Q).map
        (fun Z i => Z (σ (Fin.castLE hk i))) := by
  have := LaneE.densMeas_isProbabilityMeasure hf
  have := LaneE.prodLaw_isProbabilityMeasure hf k
  let Q' : Equiv.Perm (Fin N) → Measure (Config d k) :=
    fun σ => Q.map (fun Z i => Z (σ (Fin.castLE hk i)))
  change fillLaw (prodLaw f k) (fun Z i => T (Z i)) (c • ∑ σ ∈ S, Q' σ) = _
  have hq' (σ : Equiv.Perm (Fin N)) : IsFiniteMeasure (Q' σ) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (∑ σ ∈ S, Q' σ) := ⟨by
    rw [Measure.coe_finsetSum,Finset.sum_apply,ENNReal.sum_lt_top]
    intro σ _
    have := hq' σ
    exact measure_lt_top _ _⟩
  have hTK : Measurable (fun (Z : Config d k) i => T (Z i)) :=
    Measurable.of_eval fun i => hT.comp (measurable_pi_apply i)
  rw [fillLaw_smul _ _ hTK hc,fillLaw_finset_sum _ S Q' hq' hTK]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact (fillLaw_pi_labels (densMeas f) Q hT hQ _ (σ.injective.comp (Fin.castLE_injective hk))).symm

end KineticRiesz.Impl.LaneH.GibbsUltra
