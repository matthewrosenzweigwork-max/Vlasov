import Mathlib
import TerminalFieldCoulomb.Prescribed.Mollify

/-!
# Second spatial derivative of a mollified field (part (iii) of `pres_backward_equation`, the corresponding source passage)

For a `C¹` mollifier `ρ` with compact support (`ρ ≥ 0`, `∫ ρ = 1`) and a `C¹` space field `E`
with `‖E‖ ≤ M` and `‖DE‖ ≤ B`, the mollified field `E_ρ = spaceMollify ρ E` is `C²` in space:
its derivative `D E_ρ = spaceMollifyDeriv ρ DE` (reviewed `isC1SpaceField_spaceMollify`) has
spatial derivative

  `D² E_ρ (r, x) h = ∫ (Dρ(t) h) • DE(r, x - t) dt`     (`spaceMollifyDeriv2`),

jointly continuous in `(r, x)` and bounded by `B · ∫ ‖Dρ‖` (`spaceMollify_C2`). The bound depends
on the mollifier (on `j`) and on `B` only; this is what instantiates the reviewed
`pres_backward_C2` for the fields `E_j` at fixed `j`.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal
open TerminalFieldCoulomb.Glassey

/-- The second spatial derivative of the mollified field:
`D² E_ρ (r, x) h = ∫ (Dρ(t) h) • DE(r, x - t) dt`. -/
noncomputable def spaceMollifyDeriv2 (ρ : Space → ℝ) (DE : ℝ → Space → Space →L[ℝ] Space) :
    ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space) :=
  fun r x => ∫ t, (fderiv ℝ ρ t).smulRight (DE r (x - t))

variable {ρ : Space → ℝ} {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The mollified field is `C²` in space** (part (iii) of `pres_backward_equation`): its
second derivative `spaceMollifyDeriv2 ρ DE` exists everywhere, is jointly continuous and is
bounded by `B ∫ ‖Dρ‖`. -/
theorem spaceMollify_C2 (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    (hE : IsC1SpaceField E DE) {B : ℝ} (hB : ∀ r x, ‖DE r x‖ ≤ B) :
    (∀ r x, HasFDerivAt (spaceMollifyDeriv ρ DE r) (spaceMollifyDeriv2 ρ DE r x) x) ∧
      Continuous (uncurry (spaceMollifyDeriv2 ρ DE)) ∧
      ∀ r x, ‖spaceMollifyDeriv2 ρ DE r x‖ ≤ B * ∫ t, ‖fderiv ℝ ρ t‖ := by
  have hDEc : Continuous (uncurry DE) := hE.continuous_deriv
  have hDEr : ∀ r, Continuous (DE r) := fun r => hDEc.comp (continuous_const.prodMk continuous_id)
  have hρ' : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv one_ne_zero
  have hρ'c : HasCompactSupport (fderiv ℝ ρ) := hρc.fderiv ℝ
  have hρ'i : Integrable (fderiv ℝ ρ) := hρ'.integrable_of_hasCompactSupport hρ'c
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have hpt : ∀ (u : Space →L[ℝ] ℝ) (A : Space →L[ℝ] Space), ‖A‖ ≤ B →
      ‖u.smulRight A‖ ≤ ‖u‖ * B := fun u A hA => by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)
  have hbound : Integrable fun t => ‖fderiv ℝ ρ t‖ * B := hρ'i.norm.mul_const B
  have hsR : Continuous fun p : (Space →L[ℝ] ℝ) × (Space →L[ℝ] Space) => p.1.smulRight p.2 :=
    (ContinuousLinearMap.smulRightL ℝ Space (Space →L[ℝ] Space)).continuous₂
  refine ⟨fun r x₀ => ?_, ?_, fun r x => ?_⟩
  · -- change variables `t = x - y`, differentiate `x ↦ ρ (x - y)` under the integral
    obtain ⟨Cρ, hCρ⟩ := hρ'.bounded_above_of_compact_support hρ'c
    obtain ⟨R, hR⟩ := hρ'c.isCompact.isBounded.subset_closedBall 0
    set K := closedBall x₀ (R + 1)
    have e1 : spaceMollifyDeriv ρ DE r = fun x => ∫ y, ρ (x - y) • DE r y := by
      funext x
      rw [spaceMollifyDeriv, ← integral_sub_left_eq_self _ volume x]
      simp only [sub_sub_cancel]
    have e2 : spaceMollifyDeriv2 ρ DE r x₀ = ∫ y, (fderiv ℝ ρ (x₀ - y)).smulRight (DE r y) := by
      rw [spaceMollifyDeriv2, ← integral_sub_left_eq_self _ volume x₀]
      simp only [sub_sub_cancel]
    rw [e1, e2]
    have hρd : ∀ z, HasFDerivAt ρ (fderiv ℝ ρ z) z := fun z =>
      ((hρ.differentiable one_ne_zero) z).hasFDerivAt
    have hsupp : ∀ x ∈ ball x₀ 1, ∀ y, fderiv ℝ ρ (x - y) ≠ 0 → y ∈ K := by
      intro x hx y hy
      have h1 : x - y ∈ closedBall (0 : Space) R := hR (subset_tsupport _ hy)
      rw [mem_closedBall_zero_iff] at h1
      rw [mem_ball] at hx
      rw [mem_closedBall, dist_eq_norm]
      calc ‖y - x₀‖ = ‖(x - x₀) - (x - y)‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x - y‖ := norm_sub_le _ _
        _ ≤ R + 1 := by rw [← dist_eq_norm]; linarith
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := ball x₀ 1) (ball_mem_nhds x₀ one_pos)
      (bound := K.indicator fun _ => Cρ * B)
      (F' := fun x y => (fderiv ℝ ρ (x - y)).smulRight (DE r y))
      (Eventually.of_forall fun x => ((hρ.continuous.comp (continuous_const.sub continuous_id)).smul
        (hDEr r)).aestronglyMeasurable) ?_ ?_ ?_ ?_ ?_
    · have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
      refine ((hρi.comp_sub_left x₀).norm.mul_const B).mono'
        ((hρ.continuous.comp (continuous_const.sub continuous_id)).smul (hDEr r)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB r y) (norm_nonneg _)
    · exact (hsR.comp ((hρ'.comp (continuous_const.sub continuous_id)).prodMk (hDEr r))).aestronglyMeasurable
    · refine Eventually.of_forall fun y x hx => ?_
      by_cases hy : fderiv ℝ ρ (x - y) = 0
      · rw [hy]; simp only [ContinuousLinearMap.zero_smulRight, norm_zero]
        exact indicator_nonneg (fun _ _ => mul_nonneg ((norm_nonneg _).trans (hCρ 0)) hB0) _
      · rw [indicator_of_mem (hsupp x hx y hy)]
        exact (hpt _ _ (hB r y)).trans (mul_le_mul_of_nonneg_right (hCρ _) hB0)
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (measure_closedBall_lt_top).ne)
    · refine Eventually.of_forall fun y x _ => ?_
      have h1 : HasFDerivAt (fun x => ρ (x - y)) (fderiv ℝ ρ (x - y)) x := by
        have := (hρd (x - y)).comp x ((hasFDerivAt_id x).sub_const y)
        rwa [ContinuousLinearMap.comp_id] at this
      exact h1.smul_const (DE r y)
  · have hm : ∀ p : ℝ × Space, AEStronglyMeasurable
        (fun t => (fderiv ℝ ρ t).smulRight (DE p.1 (p.2 - t))) volume := fun p =>
      (hsR.comp (hρ'.prodMk ((hDEr p.1).comp
        (continuous_const.sub continuous_id)))).aestronglyMeasurable
    have hb : ∀ p : ℝ × Space, ∀ᵐ t, ‖(fderiv ℝ ρ t).smulRight (DE p.1 (p.2 - t))‖ ≤
        ‖fderiv ℝ ρ t‖ * B := fun p => Eventually.of_forall fun t => hpt _ _ (hB _ _)
    have hcp : ∀ᵐ t, Continuous fun p : ℝ × Space => (fderiv ℝ ρ t).smulRight (DE p.1 (p.2 - t)) :=
      Eventually.of_forall fun t => hsR.comp (continuous_const.prodMk
        (hDEc.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))))
    have hc : Continuous fun p : ℝ × Space => ∫ t, (fderiv ℝ ρ t).smulRight (DE p.1 (p.2 - t)) :=
      continuous_of_dominated hm hb hbound hcp
    exact hc
  · unfold spaceMollifyDeriv2
    calc ‖∫ t, (fderiv ℝ ρ t).smulRight (DE r (x - t))‖ ≤ ∫ t, ‖fderiv ℝ ρ t‖ * B :=
          norm_integral_le_of_norm_le hbound (Eventually.of_forall fun t => hpt _ _ (hB _ _))
      _ = B * ∫ t, ‖fderiv ℝ ρ t‖ := by rw [integral_mul_const, mul_comm]

/-- **Mollified fields at fixed `j`** (packaged instance of the hypotheses of the reviewed
`pres_backward_C2`): for a `C¹` compactly supported probability density `ρ` and a `C¹` field
`E` with `‖E‖ ≤ M`, `‖DE‖ ≤ B`, the field `E_ρ` is a `C¹` space field with `‖E_ρ‖ ≤ M`,
`‖D E_ρ‖ ≤ B`, twice differentiable in space with jointly continuous second derivative bounded by
`B ∫ ‖Dρ‖`. -/
theorem spaceMollify_isC2 (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) (hE : IsC1SpaceField E DE) {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M)
    (hB : ∀ r x, ‖DE r x‖ ≤ B) :
    IsC1SpaceField (spaceMollify ρ E) (spaceMollifyDeriv ρ DE) ∧
      (∀ r x, ‖spaceMollify ρ E r x‖ ≤ M) ∧ (∀ r x, ‖spaceMollifyDeriv ρ DE r x‖ ≤ B) ∧
      (∀ r x, HasFDerivAt (spaceMollifyDeriv ρ DE r) (spaceMollifyDeriv2 ρ DE r x) x) ∧
      Continuous (uncurry (spaceMollifyDeriv2 ρ DE)) ∧
      ∀ r x, ‖spaceMollifyDeriv2 ρ DE r x‖ ≤ B * ∫ t, ‖fderiv ℝ ρ t‖ := by
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
  obtain ⟨h1, h2, h3, -⟩ := isC1SpaceField_spaceMollify hρi hρ0 hρ1 hE hM
  exact ⟨h1, h2, h3 B hB, spaceMollify_C2 hρ hρc hE hB⟩

end TerminalFieldCoulomb.Prescribed
