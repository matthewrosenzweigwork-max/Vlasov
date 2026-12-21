module

public import KineticRiesz.Impl.LaneC.FailIII.SplitSep

/-!
# th:failure (iii), node Fiii5 (part 5e, generic core): sections bounded almost surely, Fubini over phases

Source l.6358-6366: the law of the selected endpoints is bounded "conditionally on the unselected groups and
on the internal phases", then integrated over the internal phases. Two generic measure-theory steps:

* `cond_sepOff_le_ae`: `cond_sepOff_le` (5a) with the section bound required only for almost every
  unselected tuple `r` (the section bound of 5c needs every group's internal phase in the compact `K`,
  which holds almost surely);
* `pi_sel_le_lintegral`: on the selected coordinates (indexed through `σ : Fin q ≃ {i // sel i}`), the
  product law of `(centre/boost, phase)` pairs is bounded by `∫⁻ F` over the phases, when for almost every
  phase tuple `θs` the centre/boost section has `cp^q`-measure at most `F θs` (Tonelli);
* `cond_sepOff_le_lintegral`: the two combined.

Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

section AE

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

/-- Fiii5 (5a, almost-sure form): a section bound for almost every unselected tuple suffices. -/
theorem cond_sepOff_le_ae (μ : Measure α) [IsProbabilityMeasure μ] (g : α → E) (δ : ℝ) {n : ℕ}
    (sel : Fin n → Prop) [DecidablePred sel] {B : Set (Fin n → α)} (hB : MeasurableSet B)
    (hS : MeasurableSet (sepOff g δ sel)) {c : ℝ≥0∞}
    (hc : ∀ᵐ r ∂(Measure.pi fun _ : {i // ¬ sel i} => μ), Measure.pi (fun _ : {i // sel i} => μ)
        {s | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => α) sel).symm (s, r) ∈ B} ≤ c) :
    (Measure.pi fun _ : Fin n => μ)[|sepOff g δ sel] B ≤ c := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => α) sel with he
  set π := Measure.pi fun _ : Fin n => μ with hπ
  set π₁ := Measure.pi fun _ : {i // sel i} => μ with hπ₁
  set π₂ := Measure.pi fun _ : {i // ¬ sel i} => μ with hπ₂
  have hmp : MeasurePreserving e π (π₁.prod π₂) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) sel
  set S' : Set ({i // ¬ sel i} → α) := KineticRiesz.Impl.Deletion.sepSet g δ {i // ¬ sel i} with hS'
  have hSe : sepOff g δ sel = e ⁻¹' (univ ×ˢ S') := sepOff_eq_preimage g δ sel
  have hpre : ∀ X : Set (Fin n → α), e ⁻¹' (e.symm ⁻¹' X) = X := fun X => by
    ext ϖ; simp
  have hSmass : π (sepOff g δ sel) = π₂ S' := by
    rw [hSe, ← e.map_apply, hmp.map_eq, Measure.prod_prod, measure_univ, one_mul]
  set W := e.symm ⁻¹' (sepOff g δ sel ∩ B) with hW
  have hWm : MeasurableSet W := e.symm.measurable (hS.inter hB)
  have hjoint : π (sepOff g δ sel ∩ B) ≤ c * π₂ S' := by
    have h1 : π (sepOff g δ sel ∩ B) = (π₁.prod π₂) W := by
      rw [← hmp.map_eq, e.map_apply, hW, hpre]
    rw [h1, Measure.prod_apply_symm hWm]
    calc ∫⁻ y, π₁ ((fun x => (x, y)) ⁻¹' W) ∂π₂
        ≤ ∫⁻ y, (toMeasurable π₂ S').indicator (fun _ => c) y ∂π₂ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hc] with y hcy
          by_cases hy : y ∈ S'
          · rw [indicator_of_mem (subset_toMeasurable π₂ S' hy)]
            exact (measure_mono fun x hx => hx.2).trans hcy
          · have hempty : (fun x => (x, y)) ⁻¹' W = ∅ := by
              ext x
              simp only [mem_preimage, mem_empty_iff_false, iff_false, hW]
              intro hx
              have h2 : e (e.symm (x, y)) ∈ univ ×ˢ S' := by
                have := hx.1
                rw [hSe] at this
                exact this
              rw [MeasurableEquiv.apply_symm_apply] at h2
              exact hy h2.2
            rw [hempty, measure_empty]
            exact bot_le
      _ = c * π₂ S' := by
          rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]
  rw [cond_apply hS, hSmass]
  by_cases hx : π₂ S' = 0
  · have h0 : π (sepOff g δ sel ∩ B) = 0 := le_antisymm (by simpa [hx] using hjoint) bot_le
    rw [h0, mul_zero]
    exact bot_le
  · calc (π₂ S')⁻¹ * π (sepOff g δ sel ∩ B) ≤ (π₂ S')⁻¹ * (c * π₂ S') := by gcongr
      _ = c := by
          rw [mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel hx (measure_ne_top _ _), one_mul]

end AE

section Fubini

variable {P Θ : Type*} [MeasurableSpace P] [MeasurableSpace Θ]

/-- Fiii5 (5e core): Tonelli over the selected internal phases. -/
theorem pi_sel_le_lintegral (cp : Measure P) [SigmaFinite cp] (θ : Measure Θ) [SigmaFinite θ]
    {n q : ℕ} {sel : Fin n → Prop} [DecidablePred sel] (σ : Fin q ≃ {i // sel i})
    {S : Set ({i // sel i} → P × Θ)}
    (hS : MeasurableSet S) {F : (Fin q → Θ) → ℝ≥0∞}
    (hF : ∀ᵐ θs ∂(Measure.pi fun _ : Fin q => θ), (Measure.pi fun _ : Fin q => cp)
        {z | MeasurableEquiv.piCongrLeft (fun _ : {i // sel i} => P × Θ) σ (fun l => (z l, θs l)) ∈ S} ≤
        F θs) :
    Measure.pi (fun _ : {i // sel i} => cp.prod θ) S ≤ ∫⁻ θs, F θs ∂(Measure.pi fun _ : Fin q => θ) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : {i // sel i} => cp.prod θ) σ
  have h2 := measurePreserving_arrowProdEquivProdArrow P Θ (Fin q) (fun _ => cp) (fun _ => θ)
  have hS1 : MeasurableSet (MeasurableEquiv.piCongrLeft (fun _ : {i // sel i} => P × Θ) σ ⁻¹' S) :=
    (MeasurableEquiv.piCongrLeft (fun _ : {i // sel i} => P × Θ) σ).measurable hS
  have hS2 : MeasurableSet ((MeasurableEquiv.arrowProdEquivProdArrow P Θ (Fin q)).symm ⁻¹'
      (MeasurableEquiv.piCongrLeft (fun _ : {i // sel i} => P × Θ) σ ⁻¹' S)) :=
    (MeasurableEquiv.arrowProdEquivProdArrow P Θ (Fin q)).symm.measurable hS1
  rw [← h1.measure_preimage hS.nullMeasurableSet,
    ← (MeasurePreserving.symm _ h2).measure_preimage hS1.nullMeasurableSet,
    Measure.prod_apply_symm hS2]
  refine lintegral_mono_ae ?_
  filter_upwards [hF] with θs h
  exact h

/-- Fiii5 (5e core): conditioning on `sepOff`, almost-sure section bounds, Tonelli over the selected phases. -/
theorem cond_sepOff_le_lintegral {E : Type*} [NormedAddCommGroup E] (cp : Measure P)
    [IsProbabilityMeasure cp] (θ : Measure Θ) [IsProbabilityMeasure θ] (g : P × Θ → E) (δ : ℝ)
    {n q : ℕ} (sel : Fin n → Prop) [DecidablePred sel] (σ : Fin q ≃ {i // sel i})
    {B : Set (Fin n → P × Θ)} (hB : MeasurableSet B) (hS : MeasurableSet (sepOff g δ sel))
    {F : (Fin q → Θ) → ℝ≥0∞}
    (hF : ∀ᵐ r ∂(Measure.pi fun _ : {i // ¬ sel i} => cp.prod θ),
      ∀ᵐ θs ∂(Measure.pi fun _ : Fin q => θ), (Measure.pi fun _ : Fin q => cp)
        {z | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => P × Θ) sel).symm
          (MeasurableEquiv.piCongrLeft (fun _ : {i // sel i} => P × Θ) σ (fun l => (z l, θs l)), r) ∈ B} ≤
        F θs) :
    (Measure.pi fun _ : Fin n => cp.prod θ)[|sepOff g δ sel] B ≤
      ∫⁻ θs, F θs ∂(Measure.pi fun _ : Fin q => θ) := by
  refine cond_sepOff_le_ae (cp.prod θ) g δ sel hB hS ?_
  filter_upwards [hF] with r hr
  have hSr : MeasurableSet {s : {i // sel i} → P × Θ |
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => P × Θ) sel).symm (s, r) ∈ B} :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => P × Θ) sel).symm.measurable.comp
      (measurable_id.prodMk measurable_const) hB
  exact pi_sel_le_lintegral cp θ σ hSr hr

end Fubini

end KineticRiesz.Impl.LaneC.FailIII
