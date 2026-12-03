import Mathlib
import TerminalFieldCoulomb.Prescribed.MollifyC2

/-!
# Third spatial derivative of a mollified field (A57 item 1; manuscript the corresponding source passage, the corresponding source passage, the corresponding source passage)

For a `C²` mollifier `ρ` with compact support and a `C¹` space field `E` with `‖DE‖ ≤ B`, the
mollified field `E_ρ = spaceMollify ρ E` is `C³` in space with
`D³ E_ρ (r, x) h₁ h₂ h₃ = ∫ (D²ρ(t) h₁ h₂) • DE(r, x - t) h₃ dt` (`spaceMollifyDeriv3`),
jointly continuous in `(r, x)`, bounded by `B ∫ ‖D²ρ‖` (`spaceMollify_C3`); the bounds depend on the
mollifier and on `B` only. Also `exists_spaceMollifier`: a concrete smooth compactly supported
probability density exists (normalized Mathlib `ContDiffBump`).
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ContDiff
open TerminalFieldCoulomb.Glassey

set_option maxSynthPendingDepth 4

/-- `u ↦ u.smulRight A` as a continuous linear map in `u`. -/
noncomputable def smulRightFlip (A : Space →L[ℝ] Space) :
    (Space →L[ℝ] ℝ) →L[ℝ] (Space →L[ℝ] (Space →L[ℝ] Space)) :=
  (ContinuousLinearMap.smulRightL ℝ Space (Space →L[ℝ] Space)).flip A

theorem smulRightFlip_apply (A : Space →L[ℝ] Space) (u : Space →L[ℝ] ℝ) :
    smulRightFlip A u = u.smulRight A := rfl

theorem norm_smulRightFlip_le (A : Space →L[ℝ] Space) : ‖smulRightFlip A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => by
    rw [smulRightFlip_apply, ContinuousLinearMap.norm_smulRight_apply, mul_comm]

/-- The third spatial derivative of the mollified field:
`D³ E_ρ (r, x) h₁ h₂ h₃ = ∫ (D²ρ(t) h₁ h₂) • DE(r, x - t) h₃ dt`. -/
noncomputable def spaceMollifyDeriv3 (ρ : Space → ℝ) (DE : ℝ → Space → Space →L[ℝ] Space) :
    ℝ → Space → Space →L[ℝ] (Space →L[ℝ] (Space →L[ℝ] Space)) :=
  fun r x => ∫ t, (smulRightFlip (DE r (x - t))).comp (fderiv ℝ (fderiv ℝ ρ) t)

/-- A smooth compactly supported probability density on `ℝ³` exists. -/
theorem exists_spaceMollifier :
    ∃ ρ : Space → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ y, 0 ≤ ρ y) ∧ ∫ y, ρ y = 1 := by
  let b : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed,
    fun y => b.nonneg_normed y, b.integral_normed⟩

variable {ρ : Space → ℝ} {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The mollified field is `C³` in space**: the second derivative `spaceMollifyDeriv2 ρ DE`
has everywhere the derivative `spaceMollifyDeriv3 ρ DE`, which is jointly continuous and bounded by
`B ∫ ‖D²ρ‖`. -/
theorem spaceMollify_C3 (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    (hE : IsC1SpaceField E DE) {B : ℝ} (hB : ∀ r x, ‖DE r x‖ ≤ B) :
    (∀ r x, HasFDerivAt (spaceMollifyDeriv2 ρ DE r) (spaceMollifyDeriv3 ρ DE r x) x) ∧
      Continuous (uncurry (spaceMollifyDeriv3 ρ DE)) ∧
      ∀ r x, ‖spaceMollifyDeriv3 ρ DE r x‖ ≤ B * ∫ t, ‖fderiv ℝ (fderiv ℝ ρ) t‖ := by
  have hDEc : Continuous (uncurry DE) := hE.continuous_deriv
  have hDEr : ∀ r, Continuous (DE r) := fun r => hDEc.comp (continuous_const.prodMk continuous_id)
  have hρ1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  have hρ' : Continuous (fderiv ℝ ρ) := hρ1.continuous
  have hρ'c : HasCompactSupport (fderiv ℝ ρ) := hρc.fderiv ℝ
  have hρ'' : Continuous (fderiv ℝ (fderiv ℝ ρ)) := hρ1.continuous_fderiv one_ne_zero
  have hρ''c : HasCompactSupport (fderiv ℝ (fderiv ℝ ρ)) := hρ'c.fderiv ℝ
  have hρ''i : Integrable (fderiv ℝ (fderiv ℝ ρ)) := hρ''.integrable_of_hasCompactSupport hρ''c
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have hpt : ∀ (A : Space →L[ℝ] Space) (w : Space →L[ℝ] (Space →L[ℝ] ℝ)), ‖A‖ ≤ B →
      ‖(smulRightFlip A).comp w‖ ≤ ‖w‖ * B := fun A w hA =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right ((norm_smulRightFlip_le A).trans hA) (norm_nonneg _)).trans_eq
        (mul_comm _ _))
  have hbound : Integrable fun t => ‖fderiv ℝ (fderiv ℝ ρ) t‖ * B := hρ''i.norm.mul_const B
  have hcm : Continuous fun p : (Space →L[ℝ] Space) × (Space →L[ℝ] (Space →L[ℝ] ℝ)) =>
      (smulRightFlip p.1).comp p.2 := by
    have h1 : Continuous fun A : Space →L[ℝ] Space => smulRightFlip A :=
      (ContinuousLinearMap.smulRightL ℝ Space (Space →L[ℝ] Space)).flip.continuous
    exact (h1.comp continuous_fst).clm_comp continuous_snd
  refine ⟨fun r x₀ => ?_, ?_, fun r x => ?_⟩
  · obtain ⟨Cρ, hCρ⟩ := hρ''.bounded_above_of_compact_support hρ''c
    obtain ⟨R, hR⟩ := hρ''c.isCompact.isBounded.subset_closedBall 0
    set K := closedBall x₀ (R + 1)
    have e1 : spaceMollifyDeriv2 ρ DE r = fun x => ∫ y, (fderiv ℝ ρ (x - y)).smulRight (DE r y) := by
      funext x
      rw [spaceMollifyDeriv2, ← integral_sub_left_eq_self _ volume x]
      simp only [sub_sub_cancel]
    have e2 : spaceMollifyDeriv3 ρ DE r x₀ =
        ∫ y, (smulRightFlip (DE r y)).comp (fderiv ℝ (fderiv ℝ ρ) (x₀ - y)) := by
      rw [spaceMollifyDeriv3, ← integral_sub_left_eq_self _ volume x₀]
      simp only [sub_sub_cancel]
    rw [e1, e2]
    have hρd : ∀ z, HasFDerivAt (fderiv ℝ ρ) (fderiv ℝ (fderiv ℝ ρ) z) z := fun z =>
      ((hρ1.differentiable one_ne_zero) z).hasFDerivAt
    have hsupp : ∀ x ∈ ball x₀ 1, ∀ y, fderiv ℝ (fderiv ℝ ρ) (x - y) ≠ 0 → y ∈ K := by
      intro x hx y hy
      have h1 : x - y ∈ closedBall (0 : Space) R := hR (subset_tsupport _ hy)
      rw [mem_closedBall_zero_iff] at h1
      rw [mem_ball] at hx
      rw [mem_closedBall, dist_eq_norm]
      calc ‖y - x₀‖ = ‖(x - x₀) - (x - y)‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x - y‖ := norm_sub_le _ _
        _ ≤ R + 1 := by rw [← dist_eq_norm]; linarith
    have hsR : Continuous fun p : (Space →L[ℝ] ℝ) × (Space →L[ℝ] Space) => p.1.smulRight p.2 :=
      (ContinuousLinearMap.smulRightL ℝ Space (Space →L[ℝ] Space)).continuous₂
    have hmeas : ∀ x, AEStronglyMeasurable
        (fun y => (fderiv ℝ ρ (x - y)).smulRight (DE r y)) volume := fun x =>
      (hsR.comp ((hρ'.comp (continuous_const.sub continuous_id)).prodMk (hDEr r))).aestronglyMeasurable
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := ball x₀ 1)
      (ball_mem_nhds x₀ one_pos) (bound := K.indicator fun _ => Cρ * B)
      (F' := fun x y => (smulRightFlip (DE r y)).comp (fderiv ℝ (fderiv ℝ ρ) (x - y)))
      (Eventually.of_forall hmeas) ?_ ?_ ?_ ?_ ?_
    · have hρ'i : Integrable (fderiv ℝ ρ) := hρ'.integrable_of_hasCompactSupport hρ'c
      refine ((hρ'i.comp_sub_left x₀).norm.mul_const B).mono'
        (hmeas x₀) (Eventually.of_forall fun y => ?_)
      have := ContinuousLinearMap.norm_smulRight_apply (fderiv ℝ ρ (x₀ - y)) (DE r y)
      rw [this]
      exact mul_le_mul_of_nonneg_left (hB r y) (norm_nonneg _)
    · exact (hcm.comp ((hDEr r).prodMk
        (hρ''.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
    · refine Eventually.of_forall fun y x hx => ?_
      by_cases hy : fderiv ℝ (fderiv ℝ ρ) (x - y) = 0
      · rw [hy]
        have : (smulRightFlip (DE r y)).comp (0 : Space →L[ℝ] (Space →L[ℝ] ℝ)) = 0 :=
          ContinuousLinearMap.comp_zero _
        rw [this, norm_zero]
        exact indicator_nonneg (fun _ _ => mul_nonneg ((norm_nonneg _).trans (hCρ 0)) hB0) _
      · rw [indicator_of_mem (hsupp x hx y hy)]
        exact (hpt _ _ (hB r y)).trans (mul_le_mul_of_nonneg_right (hCρ _) hB0)
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (measure_closedBall_lt_top).ne)
    · refine Eventually.of_forall fun y x _ => ?_
      have h1 : HasFDerivAt (fun x => fderiv ℝ ρ (x - y)) (fderiv ℝ (fderiv ℝ ρ) (x - y)) x := by
        have := (hρd (x - y)).comp x ((hasFDerivAt_id x).sub_const y)
        rwa [ContinuousLinearMap.comp_id] at this
      exact (smulRightFlip (DE r y)).hasFDerivAt.comp x h1
  · have hm : ∀ p : ℝ × Space, AEStronglyMeasurable
        (fun t => (smulRightFlip (DE p.1 (p.2 - t))).comp (fderiv ℝ (fderiv ℝ ρ) t)) volume :=
      fun p => (hcm.comp (((hDEr p.1).comp (continuous_const.sub continuous_id)).prodMk
        hρ'')).aestronglyMeasurable
    have hb : ∀ p : ℝ × Space, ∀ᵐ t, ‖(smulRightFlip (DE p.1 (p.2 - t))).comp
        (fderiv ℝ (fderiv ℝ ρ) t)‖ ≤ ‖fderiv ℝ (fderiv ℝ ρ) t‖ * B :=
      fun p => Eventually.of_forall fun t => hpt _ _ (hB _ _)
    have hcp : ∀ᵐ t, Continuous fun p : ℝ × Space =>
        (smulRightFlip (DE p.1 (p.2 - t))).comp (fderiv ℝ (fderiv ℝ ρ) t) :=
      Eventually.of_forall fun t => hcm.comp ((hDEc.comp (continuous_fst.prodMk
        (continuous_snd.sub continuous_const))).prodMk continuous_const)
    exact continuous_of_dominated hm hb hbound hcp
  · unfold spaceMollifyDeriv3
    calc ‖∫ t, (smulRightFlip (DE r (x - t))).comp (fderiv ℝ (fderiv ℝ ρ) t)‖
        ≤ ∫ t, ‖fderiv ℝ (fderiv ℝ ρ) t‖ * B :=
          norm_integral_le_of_norm_le hbound (Eventually.of_forall fun t => hpt _ _ (hB _ _))
      _ = B * ∫ t, ‖fderiv ℝ (fderiv ℝ ρ) t‖ := by rw [integral_mul_const, mul_comm]

/-- Each time slice of the mollified field is `C³` in space, with derivatives
`spaceMollifyDeriv`, `spaceMollifyDeriv2`, `spaceMollifyDeriv3`. -/
theorem contDiff_three_spaceMollify (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1) (hE : IsC1SpaceField E DE) {M B : ℝ}
    (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B) (r : ℝ) :
    ContDiff ℝ 3 (spaceMollify ρ E r) := by
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
  obtain ⟨h1, -, -, -⟩ := isC1SpaceField_spaceMollify hρi hρ0 hρ1 hE hM
  obtain ⟨hd2, -, -⟩ := spaceMollify_C2 (hρ.of_le (by norm_num)) hρc hE hB
  obtain ⟨hd3, hc3, -⟩ := spaceMollify_C3 hρ hρc hE hB
  refine (contDiff_succ_iff_hasFDerivAt (n := 2)).2 ⟨spaceMollifyDeriv ρ DE r, ?_, h1.hasFDerivAt r⟩
  refine (contDiff_succ_iff_hasFDerivAt (n := 1)).2 ⟨spaceMollifyDeriv2 ρ DE r, ?_, hd2 r⟩
  refine (contDiff_succ_iff_hasFDerivAt (n := 0)).2 ⟨spaceMollifyDeriv3 ρ DE r, ?_, hd3 r⟩
  exact contDiff_zero.2 (hc3.comp (continuous_const.prodMk continuous_id))

/-- **Mollified fields at fixed `j` (`C³` version)**: for a `C²` compactly supported probability
density `ρ` and a `C¹` field `E` with `‖E‖ ≤ M`, `‖DE‖ ≤ B`, the field `E_ρ` is a `C¹` space field
with `‖E_ρ‖ ≤ M`, `‖D E_ρ‖ ≤ B`, `C³` in space for every time, with jointly continuous derivatives
of orders two and three bounded by `B ∫ ‖Dρ‖` and `B ∫ ‖D²ρ‖`. -/
theorem spaceMollify_isC3 (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) (hE : IsC1SpaceField E DE) {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M)
    (hB : ∀ r x, ‖DE r x‖ ≤ B) :
    IsC1SpaceField (spaceMollify ρ E) (spaceMollifyDeriv ρ DE) ∧
      (∀ r x, ‖spaceMollify ρ E r x‖ ≤ M) ∧ (∀ r x, ‖spaceMollifyDeriv ρ DE r x‖ ≤ B) ∧
      (∀ r, ContDiff ℝ 3 (spaceMollify ρ E r)) ∧
      (∀ r x, HasFDerivAt (spaceMollifyDeriv ρ DE r) (spaceMollifyDeriv2 ρ DE r x) x) ∧
      (∀ r x, HasFDerivAt (spaceMollifyDeriv2 ρ DE r) (spaceMollifyDeriv3 ρ DE r x) x) ∧
      Continuous (uncurry (spaceMollifyDeriv2 ρ DE)) ∧
      Continuous (uncurry (spaceMollifyDeriv3 ρ DE)) ∧
      (∀ r x, ‖spaceMollifyDeriv2 ρ DE r x‖ ≤ B * ∫ t, ‖fderiv ℝ ρ t‖) ∧
      ∀ r x, ‖spaceMollifyDeriv3 ρ DE r x‖ ≤ B * ∫ t, ‖fderiv ℝ (fderiv ℝ ρ) t‖ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := spaceMollify_isC2 (hρ.of_le (by norm_num)) hρc hρ0 hρ1 hE hM hB
  obtain ⟨k1, k2, k3⟩ := spaceMollify_C3 hρ hρc hE hB
  exact ⟨h1, h2, h3, contDiff_three_spaceMollify hρ hρc hρ0 hρ1 hE hM hB, h4, k1, h5, k2, h6, k3⟩

end TerminalFieldCoulomb.Prescribed
