module
public import KineticRiesz.Ext.KRLaw.Cap
public import KineticRiesz.Impl.LaneC.FailIII.SplitSepAE
public import KineticRiesz.Impl.LaneC.FailIII.Fill
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}


open KineticRiesz.Impl.LaneC.FailIII
abbrev Inside (d : ℕ) := (ℝ × Pos d × Pos d × ℝ) × ℝ
/-- The section argument in SplitSepAE with the admissibility event on the unselected pairs. -/
theorem cond_off_le_ae (μ : Measure (Param d)) [IsProbabilityMeasure μ] (h ρ V : ℝ) (G : Set (Param d)) {n : ℕ}
    (sel : Fin n → Prop) [DecidablePred sel] {B : Set (Fin n → Param d)} (hB : MeasurableSet B)
    (hS : MeasurableSet (off h ρ V G sel)) {c : ℝ≥0∞}
    (hc : ∀ᵐ r ∂(Measure.pi fun _ : {i // ¬ sel i} => μ), Measure.pi (fun _ : {i // sel i} => μ)
        {s | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Param d) sel).symm (s, r) ∈ B} ≤ c) :
    (Measure.pi fun _ : Fin n => μ)[|off h ρ V G sel] B ≤ c := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Param d) sel with he
  set π := Measure.pi fun _ : Fin n => μ with hπ
  set π₁ := Measure.pi fun _ : {i // sel i} => μ with hπ₁
  set π₂ := Measure.pi fun _ : {i // ¬ sel i} => μ with hπ₂
  have hmp : MeasurePreserving e π (π₁.prod π₂) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) sel
  set S' : Set ({i // ¬ sel i} → Param d) := valid h ρ V G {i // ¬ sel i} with hS'
  have hSe : off h ρ V G sel = e ⁻¹' (univ ×ˢ S') := by
    ext ω
    simp only [off,mem_ofPred_eq,mem_preimage,mem_prod,mem_univ,true_and]
    rfl
  have hpre : ∀ X : Set (Fin n → Param d), e ⁻¹' (e.symm ⁻¹' X) = X := fun X => by
    ext ϖ; simp
  have hSmass : π (off h ρ V G sel) = π₂ S' := by
    rw [hSe, ← e.map_apply, hmp.map_eq, Measure.prod_prod, measure_univ, one_mul]
  set W := e.symm ⁻¹' (off h ρ V G sel ∩ B) with hW
  have hWm : MeasurableSet W := e.symm.measurable (hS.inter hB)
  have hjoint : π (off h ρ V G sel ∩ B) ≤ c * π₂ S' := by
    have h1 : π (off h ρ V G sel ∩ B) = (π₁.prod π₂) W := by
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
  · have h0 : π (off h ρ V G sel ∩ B) = 0 := le_antisymm (by simpa [hx] using hjoint) bot_le
    rw [h0, mul_zero]
    exact bot_le
  · calc (π₂ S')⁻¹ * π (off h ρ V G sel ∩ B) ≤ (π₂ S')⁻¹ * (c * π₂ S') := by gcongr
      _ = c := by
          rw [mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel hx (measure_ne_top _ _), one_mul]


theorem cond_off_le_lintegral (cp : Measure (Pos d × Pos d)) [IsProbabilityMeasure cp]
    (θ : Measure (Inside d)) [IsProbabilityMeasure θ] (h ρ V : ℝ) (G : Set (Param d))
    {n q : ℕ} (sel : Fin n → Prop) [DecidablePred sel] (σ : Fin q ≃ {i // sel i})
    {B : Set (Fin n → Param d)} (hB : MeasurableSet B) (hS : MeasurableSet (off h ρ V G sel))
    {F : (Fin q → Inside d) → ℝ≥0∞}
    (hF : ∀ᵐ r ∂(Measure.pi fun _ : {i // ¬ sel i} => cp.prod θ),
      ∀ᵐ θs ∂(Measure.pi fun _ : Fin q => θ), (Measure.pi fun _ : Fin q => cp)
        {z | (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Param d) sel).symm
          (MeasurableEquiv.piCongrLeft (fun _ : {i // sel i} => Param d) σ (fun l => (z l, θs l)), r) ∈ B} ≤
        F θs) :
    (Measure.pi fun _ : Fin n => cp.prod θ)[|off h ρ V G sel] B ≤
      ∫⁻ θs, F θs ∂(Measure.pi fun _ : Fin q => θ) := by
  refine cond_off_le_ae (cp.prod θ) h ρ V G sel hB hS ?_
  filter_upwards [hF] with r hr
  have hSr : MeasurableSet {s : {i // sel i} → Param d |
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Param d) sel).symm (s, r) ∈ B} :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Param d) sel).symm.measurable.comp
      (measurable_id.prodMk measurable_const) hB
  exact pi_sel_le_lintegral cp θ σ hSr hr


end KineticRiesz.Pro.Round
