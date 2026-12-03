import Mathlib
import TerminalFieldCoulomb.Hierarchy.EnlargedLaunch

/-!
# Slicing the acceptance event of the product extension

On `(Ω × ℝ, P ⊗ Unif[0,1])` with acceptance event `𝒜 = {ξ < a(ω)}`, `ξ = Prod.snd`:

* `lintegral_accept_le`: a bound valid on every level set `{u < a}` (for a.e. `u ∈ [0,1]`)
  integrates to the acceptance event (companion of `lintegral_reject_le`);
* `ae_le_of_accept`: an a.s. statement on `𝒜` is an a.s. statement on `{0 < a}`.
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open TerminalFieldCoulomb

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Bounds on the level sets `{u < a}` for a.e. `u ∈ [0,1]` integrate to the acceptance event. -/
theorem lintegral_accept_le {a : Ω → ℝ} (ha : Measurable a) {G H : Ω → ℝ≥0∞}
    (hG : AEMeasurable G P) (hH : AEMeasurable H P)
    (h : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)),
      ∫⁻ ω in {ω | u < a ω}, G ω ∂P ≤ ∫⁻ ω in {ω | u < a ω}, H ω ∂P) :
    ∫⁻ ω', {ω' : Ω × ℝ | ω'.2 < a ω'.1}.indicator (fun ω' => G ω'.1) ω'
        ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) ≤
      ∫⁻ ω', {ω' : Ω × ℝ | ω'.2 < a ω'.1}.indicator (fun ω' => H ω'.1) ω'
        ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have hU := isProbabilityMeasure_unif
  have hS : MeasurableSet {ω' : Ω × ℝ | ω'.2 < a ω'.1} :=
    measurableSet_lt measurable_snd (ha.comp measurable_fst)
  have hq := (measurePreserving_fst (μ := P)
    (ν := volume.restrict (Icc (0 : ℝ) 1))).quasiMeasurePreserving
  have hfm : ∀ {K : Ω → ℝ≥0∞}, AEMeasurable K P →
      AEMeasurable ({ω' : Ω × ℝ | ω'.2 < a ω'.1}.indicator fun ω' => K ω'.1)
        (P.prod (volume.restrict (Icc (0 : ℝ) 1))) := fun hK =>
    (hK.comp_quasiMeasurePreserving hq).indicator hS
  rw [lintegral_prod_symm _ (hfm hG), lintegral_prod_symm _ (hfm hH)]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with u hu
  have e : ∀ {K : Ω → ℝ≥0∞}, (∫⁻ ω, {ω' : Ω × ℝ | ω'.2 < a ω'.1}.indicator
      (fun ω' => K ω'.1) (ω, u) ∂P) = ∫⁻ ω in {ω | u < a ω}, K ω ∂P := by
    intro K
    have hms : MeasurableSet {ω | u < a ω} := measurableSet_lt measurable_const ha
    rw [← lintegral_indicator hms]
    refine lintegral_congr fun ω => ?_
    simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [e, e]
  exact hu

omit [IsProbabilityMeasure P] in
/-- An a.s. statement on the acceptance event `{ξ < a(ω)}` is an a.s. statement on `{0 < a}`. -/
theorem ae_of_accept {a : Ω → ℝ} {p : Ω → Prop}
    (h : ∀ᵐ ω' ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))), ω'.2 < a ω'.1 → p ω'.1) :
    ∀ᵐ ω ∂P, 0 < a ω → p ω := by
  have h1 := Measure.ae_ae_of_ae_prod h
  filter_upwards [h1] with ω hω ha
  by_contra hp
  have h2 : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), ¬ u < a ω := by
    filter_upwards [hω] with u hu hlt using hp (hu hlt)
  have h3 : (volume.restrict (Icc (0 : ℝ) 1)) {u | u < a ω} = 0 := by
    rw [ae_iff] at h2
    simpa using h2
  have h4 : (volume.restrict (Icc (0 : ℝ) 1)) {u | u < a ω} ≠ 0 := by
    have hm : MeasurableSet {u : ℝ | u < a ω} := measurableSet_Iio
    rw [Measure.restrict_apply hm]
    have : Ico (0 : ℝ) (min (a ω) 1) ⊆ {u | u < a ω} ∩ Icc 0 1 := by
      intro u hu
      exact ⟨lt_of_lt_of_le hu.2 (min_le_left _ _), hu.1, hu.2.le.trans (min_le_right _ _)⟩
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono this))
    rw [Real.volume_Ico]
    simp [ha]
  exact h4 h3

end

end TerminalFieldCoulomb.Recovery
