import Mathlib
import TerminalFieldCoulomb.Prescribed.PresC2
import TerminalFieldCoulomb.Glassey.Classical.FlowC1

/-!
# Joint regularity of the prescribed flow in the start time and the initial point

Part (i) of `pres_backward_equation` (the corresponding source passage), pathwise. For a field `E` that is `C²` in space
with `‖DE‖ ≤ B`, `‖D²E‖ ≤ B₂` and a continuous noise path `w`, at a fixed terminal time `t`:

* `presFlow_eq_ref`: all start times are handled by ONE random ODE, the noise-shifted field
  `shiftField E w 0`:
  `presFlow E w s z t = Φ₀(s, z - (0, w s - w 0), t) + (0, w t - w 0)`.
* `exists_jac_deriv_continuous` (generic flows): the derivative of the Jacobian in the initial
  point is given explicitly by the Jacobian of the cut-off augmented system `(x, J)` (as in the
  reviewed `hasFDerivAt_jac_of_C2`), hence is jointly continuous in `(t₀, x, t)` by the reviewed
  `IsC1Field.continuous_jac`.
* `presFlow_joint`: there are `J s z`, `K s z`, jointly continuous in `(s, z)`, such that for
  `t - T ≤ s ≤ t` they are the first and second derivatives of `z ↦ presFlow E w s z t`, with
  bounds `C₁`, `C₂` depending only on `B, B₂, T`; the flow itself is jointly continuous in
  `(s, z)`.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric Function
open scoped NNReal
open TerminalFieldCoulomb.Glassey

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Explicit, jointly continuous second derivative of a flow.** -/
theorem exists_jac_deriv_continuous {B₁ B₂ T : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → E → E} {Df : ℝ → E → (E →L[ℝ] E)}
      {D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E)} (hf : IsC1Field f Df),
      (∀ t x, HasFDerivAt (Df t) (D2f t x) x) → Continuous (uncurry D2f) →
      (∀ t x, ‖Df t x‖ ≤ B₁) → (∀ t x, ‖D2f t x‖ ≤ B₂) →
      ∃ K : ℝ → E → ℝ → E →L[ℝ] (E →L[ℝ] E),
        Continuous (fun p : ℝ × E × ℝ => K p.1 p.2.1 p.2.2) ∧
        ∀ t₀ t : ℝ, t₀ ≤ t → t - t₀ ≤ T → ∀ x₀ : E,
          HasFDerivAt (fun x => hf.jac t₀ x t) (K t₀ x₀ t) x₀ ∧ ‖K t₀ x₀ t‖ ≤ C := by
  set R := Real.exp (B₁ * T) with hRdef
  have hR : 0 < R := Real.exp_pos _
  obtain ⟨Cθ, hCθ, hDθ⟩ := exists_bound_fderiv_cutoff (E := E) hR
  set Ka := B₁ + (B₁ * Cθ + (R + 1) * max B₂ 0)
  have hKa : 0 ≤ Ka := by positivity
  refine ⟨Real.exp (Ka * T), (Real.exp_pos _).le, ?_⟩
  intro f Df D2f hf hD2 hD2c hDf hD2f
  have hD2f' : ∀ t x, ‖D2f t x‖ ≤ max B₂ 0 := fun t x => (hD2f t x).trans (le_max_left _ _)
  set θ := cutoff (E := E) R hR
  have hg := isC1Field_augField hf hD2 hD2c (contDiff_cutoff hR) hB₁ hDf hD2f'
    (norm_cutoff_le hR) hDθ hCθ (by positivity : (0 : ℝ) ≤ R + 1)
  refine ⟨fun t₀ x t => (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).comp
    ((hg.jac t₀ (x, ContinuousLinearMap.id ℝ E) t).comp (ContinuousLinearMap.inl ℝ E (E →L[ℝ] E))),
    ?_, ?_⟩
  · have h1 : Continuous fun p : ℝ × E × ℝ =>
        hg.jac p.1 (p.2.1, ContinuousLinearMap.id ℝ E) p.2.2 :=
      hg.continuous_jac.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk continuous_const |>.prodMk
          (continuous_snd.comp continuous_snd)))
    exact continuous_const.clm_comp (h1.clm_comp continuous_const)
  intro t₀ t ht htT x₀
  -- agreement with (flow, Jacobian) on `[t₀, t]`
  have hagree : ∀ x : E, ∀ r ∈ Icc t₀ t,
      (hf.lip.flow t₀ x r, hf.jac t₀ x r) = hg.lip.flow t₀ (x, ContinuousLinearMap.id ℝ E) r := by
    intro x
    refine hg.lip.eq_flow_of_Icc (⟨le_rfl, ht⟩ : t₀ ∈ Icc t₀ t) (fun r hr => ?_) (by
      rw [hf.lip.flow_self, hf.jac_self])
    have hd := (hf.lip.hasDerivAt_flow t₀ x r).prodMk (hf.hasDerivAt_jac t₀ x r)
    refine (hd.hasDerivWithinAt).congr_deriv ?_
    have hJ : ‖hf.jac t₀ x r‖ ≤ R := by
      refine (IsC1Field.norm_jac_le hf hB₁ hDf hr.1 x).trans (Real.exp_le_exp.2 ?_)
      exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) hB₁
    show _ = (f r (hf.lip.flow t₀ x r), (Df r (hf.lip.flow t₀ x r)).comp (θ (hf.jac t₀ x r)))
    rw [show θ (hf.jac t₀ x r) = hf.jac t₀ x r from cutoff_eq hR hJ]
  set Jg := hg.jac t₀ (x₀, ContinuousLinearMap.id ℝ E) t
  refine ⟨?_, ?_⟩
  · have h1 := (hg.hasFDerivAt_flow t₀ (x₀, ContinuousLinearMap.id ℝ E) t).comp x₀
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x₀ (ContinuousLinearMap.id ℝ E))
    have h2 := (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).hasFDerivAt.comp x₀ h1
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    have := congrArg Prod.snd (hagree x t ⟨ht, le_rfl⟩)
    simp only [comp_apply, ContinuousLinearMap.coe_snd'] at this ⊢
    exact this
  · have hJg := IsC1Field.norm_jac_le hg hKa
      (norm_augDeriv_le hB₁ hDf hD2f' (norm_cutoff_le hR) hDθ hCθ (by positivity)) ht
      (x₀, ContinuousLinearMap.id ℝ E)
    calc ‖(ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).comp
          (Jg.comp (ContinuousLinearMap.inl ℝ E (E →L[ℝ] E)))‖
        ≤ 1 * (‖Jg‖ * 1) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            (ContinuousLinearMap.norm_snd_le _ _ _)
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _)))
            (norm_nonneg _) zero_le_one)
      _ ≤ Real.exp (Ka * T) := by
          rw [one_mul, mul_one]
          exact hJg.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hKa))

end Generic

section Prescribed

variable {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} {w : ℝ → Space}

/-- **One reference ODE for all start times**: the prescribed flow from `(s, z)` is the flow of
the fixed field `shiftField E w 0` from `(s, z - (0, w s - w 0))`, translated by
`(0, w t - w 0)`. -/
theorem presFlow_eq_ref (hE : IsLipSpaceField E) (hw : Continuous w) (s : ℝ) (z : Phase)
    (t : ℝ) :
    presFlow E w s z t = (isLipField_shiftField hE hw 0).flow s (z - phase 0 (w s - w 0)) t +
      phase 0 (w t - w 0) := by
  set hb := isLipField_shiftField hE hw s
  set h0 := isLipField_shiftField hE hw 0
  set c := phase 0 (w s - w 0)
  have key : (fun r => hb.flow s z r - c) = h0.flow s (z - c) := by
    refine h0.eq_flow_of_hasDerivAt (fun r => ?_) (by rw [hb.flow_self])
    refine ((hb.hasDerivAt_flow s z r).sub_const c).congr_deriv ?_
    refine phase_ext' ?_ ?_
    · show (hb.flow s z r).vel + (w r - w s) = (hb.flow s z r - c).vel + (w r - w 0)
      rw [vel_sub]; show _ = _ - (w s - w 0) + _; abel
    · show E r (hb.flow s z r).pos = E r (hb.flow s z r - c).pos
      rw [pos_sub]; show _ = E r (_ - 0); rw [sub_zero]
  rw [presFlow_eq hE hw, ← congrFun key t]
  rw [sub_add_eq_add_sub, add_sub_assoc]
  congr 1
  show phase 0 (w t - w s) = phase 0 (w t - w 0) - phase 0 (w s - w 0)
  rw [phase_sub, sub_zero]; congr 1; abel

theorem continuous_presFlow_joint (hE : IsLipSpaceField E) (hw : Continuous w) (t : ℝ) :
    Continuous fun p : ℝ × Phase => presFlow E w p.1 p.2 t := by
  have e : (fun p : ℝ × Phase => presFlow E w p.1 p.2 t) = fun p =>
      (isLipField_shiftField hE hw 0).flow p.1 (p.2 - phase 0 (w p.1 - w 0)) t +
        phase 0 (w t - w 0) := funext fun p => presFlow_eq_ref hE hw p.1 p.2 t
  rw [e]
  refine Continuous.add ?_ continuous_const
  refine (isLipField_shiftField hE hw 0).continuous_flow_uncurry₃.comp
    (continuous_fst.prodMk ((continuous_snd.sub ?_).prodMk continuous_const))
  exact (phaseL.continuous.comp (continuous_const.prodMk
    ((hw.comp continuous_fst).sub continuous_const)))

/-- **Joint `C²` regularity of the prescribed flow** (pathwise; uniform in the noise path):
first and second derivatives in the initial point, jointly continuous in `(s, z)` and bounded by
constants depending only on `B, B₂, T`. -/
theorem presFlow_joint {B B₂ T : ℝ} (hB : 0 ≤ B) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}, IsC1SpaceField E DE →
        (∀ r x, HasFDerivAt (DE r) (D2E r x) x) → Continuous (uncurry D2E) →
        (∀ r x, ‖DE r x‖ ≤ B) → (∀ r x, ‖D2E r x‖ ≤ B₂) →
        ∀ {w : ℝ → Space}, Continuous w → ∀ t : ℝ,
        ∃ (J : ℝ → Phase → Phase →L[ℝ] Phase) (K : ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] Phase)),
          Continuous (uncurry J) ∧ Continuous (uncurry K) ∧
          ∀ s : ℝ, s ≤ t → t - s ≤ T → ∀ z,
            HasFDerivAt (fun z => presFlow E w s z t) (J s z) z ∧ ‖J s z‖ ≤ C₁ ∧
            HasFDerivAt (J s) (K s z) z ∧ ‖K s z‖ ≤ C₂ := by
  obtain ⟨C₂, hC₂, h2⟩ := exists_jac_deriv_continuous (E := Phase) (B₁ := 1 + B) (B₂ := B₂)
    (T := T) (by linarith)
  refine ⟨Real.exp ((1 + B) * T), C₂, (Real.exp_pos _).le, hC₂, ?_⟩
  intro E DE D2E hE hD2 hD2c hDE hD2E w hw t
  set hC := isC1Field_shiftField hE hw 0
  have hDF : ∀ r z, ‖charDeriv DE r z‖ ≤ 1 + B := norm_charDeriv_le hB hDE
  obtain ⟨K₀, hK₀c, hK₀⟩ := h2 hC (hasFDerivAt_charDeriv hD2) (continuous_charDeriv2 hD2c) hDF
    (norm_charDeriv2_le hD2E)
  set c : ℝ → Phase := fun s => phase 0 (w s - w 0) with hc
  have hcc : Continuous c := phaseL.continuous.comp (continuous_const.prodMk
    (hw.sub continuous_const))
  refine ⟨fun s z => hC.jac s (z - c s) t, fun s z => K₀ s (z - c s) t, ?_, ?_, ?_⟩
  · exact hC.continuous_jac.comp (continuous_fst.prodMk
      ((continuous_snd.sub (hcc.comp continuous_fst)).prodMk continuous_const))
  · exact hK₀c.comp (continuous_fst.prodMk
      ((continuous_snd.sub (hcc.comp continuous_fst)).prodMk continuous_const))
  intro s hst htT z
  have hsub : ∀ z, HasFDerivAt (fun z : Phase => z - c s) (ContinuousLinearMap.id ℝ Phase) z :=
    fun z => (hasFDerivAt_id z).sub_const _
  refine ⟨?_, ?_, ?_, (hK₀ s t hst htT (z - c s)).2⟩
  · have e : (fun z => presFlow E w s z t) = fun z => hC.lip.flow s (z - c s) t +
        phase 0 (w t - w 0) := funext fun z => presFlow_eq_ref hE.toIsLipSpaceField hw s z t
    rw [e]
    have := (hC.hasFDerivAt_flow s (z - c s) t).comp z (hsub z)
    rw [ContinuousLinearMap.comp_id] at this
    exact this.add_const _
  · exact (IsC1Field.norm_jac_le hC (by linarith) hDF hst _).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT (by linarith)))
  · have := (hK₀ s t hst htT (z - c s)).1.comp z (hsub z)
    rw [ContinuousLinearMap.comp_id] at this
    exact this

end Prescribed

end TerminalFieldCoulomb.Prescribed
