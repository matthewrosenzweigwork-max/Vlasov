module
public import KineticRiesz.Ext.KRTag.LinePrimitive
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval
namespace KineticRiesz.Pro.Tagged
variable {d : ℕ} {b : Pos d → Pos d} {M : ℝ}

lemma hasDeriv_weighted {g : Pos d → ℝ} (hi : Integrable g)
    (Y : ℝ → Pos d → Pos d) (V : Pos d → Pos d)
    (hY : ∀ t, Continuous (Y t)) (hV : Measurable V)
    (h0 : ∀ v, Y 0 v = 0)
    (hderiv : ∀ᵐ v ∂volume, HasDerivAt (fun t => Y t v) (V v) (0:ℝ))
    (hlip : ∀ x s t, ‖Y t x - Y s x‖ ≤ M * |t-s|) :
    HasDerivAt (fun t => ∫ v, g v • Y t v) (∫ v, g v • V v) (0:ℝ) := by
  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun t v => g v • Y t v) (F' := fun v => g v • V v)
    (bound := fun v => ‖g v‖ * M) (x₀ := (0:ℝ)) (s := univ)
    univ_mem (Eventually.of_forall fun t => hi.aestronglyMeasurable.smul
      (hY t).aestronglyMeasurable) ?_
    (hi.aestronglyMeasurable.smul hV.aestronglyMeasurable)
    ?_ (hi.norm.mul_const M) ?_).2
  · simp only [h0,smul_zero]
    exact integrable_zero _ _ _
  · refine Eventually.of_forall fun x => LipschitzOnWith.of_dist_le_mul fun t _ s _ => ?_
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.dist_eq]
    apply le_trans (mul_le_mul_of_nonneg_left (hlip x s t) (norm_nonneg (g x)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
  · filter_upwards [hderiv] with x hx
    exact hx.const_smul (g x)

theorem ibp_direction {d : ℕ} (f : Pos d → ℝ) (b : Pos d → Pos d) (c : Pos d)
    (hf : ContDiff ℝ 1 f) {L : ℝ≥0} (hb : LipschitzWith L b) {M : ℝ}
    (hM : ∀ v, ‖b v‖ ≤ M) (hi : Integrable f) (hi' : Integrable (fderiv ℝ f)) :
    (∫ v, f v • fderiv ℝ b v c) = -(∫ v, (fderiv ℝ f v c) • b v) := by
  let Y (t : ℝ) (v : Pos d) := b (v + t • c) - b v
  let G (v : Pos d) := fderiv ℝ f v c
  have hG : Integrable G :=
    (ContinuousLinearMap.apply ℝ ℝ c).integrable_comp hi'
  have hY (t : ℝ) : Continuous (Y t) :=
    (hb.continuous.comp (continuous_id.add continuous_const)).sub hb.continuous
  have he (t : ℝ) :
      (∫ v, f v • Y t v) = -(∫ v, G v • linePrimitive b c t v) := by
    have h₁ := (linePrimitive_cont hb.continuous c t).aestronglyMeasurable (μ := volume)
    have h₂ : ∀ᵐ v ∂volume, ‖linePrimitive b c t v‖ ≤ M * |t| :=
      Eventually.of_forall (linePrimitive_bound hM c t)
    have h₃ : ∀ᵐ v ∂volume, ‖Y t v‖ ≤ M + M :=
      Eventually.of_forall fun v => (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
    exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := f) (g := linePrimitive b c t)
      (f' := G) (g' := Y t) (v := c) (μ := volume)
      (hG.smul_bdd _ h₁ h₂)
      (hi.smul_bdd _ (hY t).aestronglyMeasurable h₃)
      (hi.smul_bdd _ h₁ h₂)
      (fun v _ => ((hf.differentiable one_ne_zero v).hasFDerivAt.hasLineDerivAt c))
      (fun v _ => linePrimitive_direction hb.continuous c t v)
  have hleft : HasDerivAt (fun t => ∫ v, f v • Y t v)
      (∫ v, f v • fderiv ℝ b v c) (0:ℝ) := by
    refine hasDeriv_weighted (M := (L:ℝ) * ‖c‖) hi Y (fun v => fderiv ℝ b v c) hY
      (measurable_fderiv_apply_const ℝ b c) ?_ ?_ ?_
    · simp [Y]
    · filter_upwards [hb.ae_differentiableAt (μ := volume)] with x hx
      have h : HasDerivAt (fun t : ℝ => b (x + t • c)) (fderiv ℝ b x c) 0 :=
        hx.hasFDerivAt.hasLineDerivAt c
      exact h.sub_const (b x)
    · intro x s t
      unfold Y
      rw [sub_sub_sub_cancel_right,← dist_eq_norm]
      refine (hb.dist_le_mul _ _).trans ?_
      rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,
        mul_comm |t-s|,mul_assoc]
  have hright : HasDerivAt (fun t => ∫ v, G v • linePrimitive b c t v)
      (∫ v, G v • b v) (0:ℝ) := by
    refine hasDeriv_weighted (M := M) hG (linePrimitive b c) b
      (linePrimitive_cont hb.continuous c) hb.continuous.measurable ?_ ?_
      (linePrimitive_lip hb.continuous hM c)
    · simp [linePrimitive]
    · refine Eventually.of_forall fun x => ?_
      simpa only [zero_smul,add_zero] using linePrimitive_deriv hb.continuous c x 0
  rw [show (fun t => ∫ v, f v • Y t v) =
    fun t => -(∫ v, G v • linePrimitive b c t v) from funext he] at hleft
  exact hleft.unique hright.neg

#print axioms ibp_direction
end KineticRiesz.Pro.Tagged
