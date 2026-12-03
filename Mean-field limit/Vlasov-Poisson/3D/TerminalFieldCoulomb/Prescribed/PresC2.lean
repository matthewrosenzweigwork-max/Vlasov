import Mathlib
import TerminalFieldCoulomb.Prescribed.PresFlow
import TerminalFieldCoulomb.Prescribed.SecondOrder

/-!
# Pathwise `C²` regularity of the prescribed flow (part of `pres_backward_equation`, the corresponding source passage)

For a field `E` that is `C²` in space (`D²E` jointly continuous) with `‖DE‖ ≤ B`, `‖D²E‖ ≤ B₂`
(e.g. a spatial mollification `E_j` at fixed `j`), and every continuous noise path `w`, the
prescribed flow map `z ↦ (Y_t, U_t)` is twice differentiable in the initial point, with first
and second derivatives bounded by constants depending only on `B`, `B₂` and `T ≥ t - s ≥ 0`
(`presFlow_C2`), uniformly in the noise path.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric Function
open scoped NNReal
open TerminalFieldCoulomb.Glassey

/-- `A ↦ velIn ∘ A ∘ posL`. -/
noncomputable def liftVel : (Space →L[ℝ] Space) →L[ℝ] (Phase →L[ℝ] Phase) :=
  (ContinuousLinearMap.compL ℝ Phase Space Phase velIn).comp
    ((ContinuousLinearMap.compL ℝ Phase Space Space).flip posL)

theorem liftVel_apply (A : Space →L[ℝ] Space) (w : Phase) :
    liftVel A w = phase 0 (A w.pos) := rfl

theorem norm_liftVel_le : ‖liftVel‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [liftVel_apply, one_mul]
  refine (norm_phase_le 0 _).trans ?_
  rw [norm_zero, zero_add]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_pos_le w) (norm_nonneg _))

/-- The constant part `w ↦ (w_v, 0)` of `charDeriv`. -/
noncomputable def charDeriv0 : Phase →L[ℝ] Phase :=
  (phaseL : (Space × Space) →L[ℝ] Phase).comp ((ContinuousLinearMap.inl ℝ Space Space).comp velL)

theorem charDeriv_eq_add (DE : ℝ → Space → Space →L[ℝ] Space) (r : ℝ) (z : Phase) :
    charDeriv DE r z = charDeriv0 + liftVel (DE r z.pos) := by
  ext1 w
  rw [charDeriv_apply, ContinuousLinearMap.add_apply, liftVel_apply]
  show phase w.vel (DE r z.pos w.pos) = phase w.vel 0 + phase 0 (DE r z.pos w.pos)
  rw [phase_add_phase, add_zero, zero_add]

/-- The second spatial derivative of the characteristic field. -/
noncomputable def charDeriv2 (D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)) :
    ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] Phase) :=
  fun r z => liftVel.comp ((D2E r z.pos).comp posL)

variable {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
  {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}

theorem hasFDerivAt_charDeriv (hD2 : ∀ r x, HasFDerivAt (DE r) (D2E r x) x) (r : ℝ) (z : Phase) :
    HasFDerivAt (charDeriv DE r) (charDeriv2 D2E r z) z := by
  have e : charDeriv DE r = fun z => charDeriv0 + liftVel (DE r z.pos) :=
    funext (charDeriv_eq_add DE r)
  rw [e]
  exact (liftVel.hasFDerivAt.comp z ((hD2 r z.pos).comp z posL.hasFDerivAt)).const_add _

theorem norm_charDeriv2_le {B₂ : ℝ} (hD2E : ∀ r x, ‖D2E r x‖ ≤ B₂) (r : ℝ) (z : Phase) :
    ‖charDeriv2 D2E r z‖ ≤ B₂ := by
  have hB₂ : 0 ≤ B₂ := (norm_nonneg (D2E r z.pos)).trans (hD2E r z.pos)
  calc ‖charDeriv2 D2E r z‖ ≤ ‖liftVel‖ * (‖D2E r z.pos‖ * ‖posL‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (B₂ * 1) := by
        gcongr
        · exact norm_liftVel_le
        · exact hD2E _ _
        · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
            rw [one_mul]; exact norm_pos_le w
    _ = B₂ := by ring

theorem continuous_charDeriv2 (hD2c : Continuous (uncurry D2E)) :
    Continuous (uncurry (charDeriv2 D2E)) := by
  show Continuous fun q : ℝ × Phase => liftVel.comp ((D2E q.1 q.2.pos).comp posL)
  have h : Continuous fun q : ℝ × Phase => D2E q.1 q.2.pos :=
    hD2c.comp (continuous_fst.prodMk (continuous_pos.comp continuous_snd))
  exact continuous_const.clm_comp (h.clm_comp continuous_const)

/-- **Pathwise `C²` regularity of the prescribed flow**, uniformly in the noise path: the flow map
has derivative `J(z)` with `‖J‖ ≤ C₁`, and `J` is differentiable with derivative `≤ C₂`. -/
theorem presFlow_C2 {B B₂ T : ℝ} (hB : 0 ≤ B) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}, IsC1SpaceField E DE →
        (∀ r x, HasFDerivAt (DE r) (D2E r x) x) → Continuous (uncurry D2E) →
        (∀ r x, ‖DE r x‖ ≤ B) → (∀ r x, ‖D2E r x‖ ≤ B₂) →
        ∀ {w : ℝ → Space}, Continuous w → ∀ s t : ℝ, s ≤ t → t - s ≤ T →
        ∃ J : Phase → Phase →L[ℝ] Phase,
          (∀ z, HasFDerivAt (fun z => presFlow E w s z t) (J z) z) ∧ (∀ z, ‖J z‖ ≤ C₁) ∧
          ∀ z, ∃ K : Phase →L[ℝ] (Phase →L[ℝ] Phase), HasFDerivAt J K z ∧ ‖K‖ ≤ C₂ := by
  obtain ⟨C₂, hC₂, h2⟩ := hasFDerivAt_jac_of_C2 (E := Phase) (B₁ := 1 + B) (B₂ := B₂) (T := T)
    (by linarith)
  refine ⟨Real.exp ((1 + B) * T), C₂, (Real.exp_pos _).le, hC₂, ?_⟩
  intro E DE D2E hE hD2 hD2c hDE hD2E w hw s t hst htT
  set hC := isC1Field_shiftField hE hw s
  have hDF : ∀ r z, ‖charDeriv DE r z‖ ≤ 1 + B := norm_charDeriv_le hB hDE
  refine ⟨fun z => hC.jac s z t, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have e : (fun z => presFlow E w s z t) = fun z => hC.lip.flow s z t + phase 0 (w t - w s) :=
      funext fun z => presFlow_eq hE.toIsLipSpaceField hw s z t
    rw [e]
    exact (hC.hasFDerivAt_flow s z t).add_const _
  · exact (IsC1Field.norm_jac_le hC (by linarith) hDF hst z).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT (by linarith)))
  · exact h2 hC (hasFDerivAt_charDeriv hD2) (continuous_charDeriv2 hD2c) hDF
      (norm_charDeriv2_le hD2E) s t hst htT z

end TerminalFieldCoulomb.Prescribed
