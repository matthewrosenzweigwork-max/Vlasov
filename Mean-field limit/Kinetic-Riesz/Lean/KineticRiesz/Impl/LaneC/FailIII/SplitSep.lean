module

public import KineticRiesz.Impl.LaneC.FailIII.CondRatio

/-!
# th:failure (iii), node Fiii5 (part 5a): splitting the selected groups off under `sepOff`

Source l.6355-6364: "we retained separation only among the unselected centers after the change of
variables". Under the product law conditioned on separation of the UNSELECTED coordinates only
(`sepOff`, the right-hand side of Fiii1's `fiii1_cond_le`), the selected coordinates are free: a bound
`c` on the selected-coordinate measure of every section `{s | e.symm (s, r) ∈ B}`, uniform over separated
unselected parts `r`, bounds the conditioned measure of `B`.

* `cond_sepOff_le` (generic: `Measure.pi` of one probability law, via `piEquivPiSubtypeProd`).

Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

/-- Fiii5 (5a): under `sepOff`, a section bound uniform in the unselected coordinates bounds the
conditioned measure. -/
theorem cond_sepOff_le (μ : Measure α) [IsProbabilityMeasure μ] (g : α → E) (δ : ℝ) {n : ℕ}
    (sel : Fin n → Prop) [DecidablePred sel] {B : Set (Fin n → α)} (hB : MeasurableSet B)
    (hS : MeasurableSet (sepOff g δ sel)) {c : ℝ≥0∞}
    (hc : ∀ r : {i // ¬ sel i} → α, Measure.pi (fun _ : {i // sel i} => μ)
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
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ S'
          · rw [indicator_of_mem (subset_toMeasurable π₂ S' hy)]
            exact (measure_mono fun x hx => hx.2).trans (hc y)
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

end KineticRiesz.Impl.LaneC.FailIII
