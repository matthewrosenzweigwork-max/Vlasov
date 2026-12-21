module
public import KineticRiesz.Pro.MainCDelete
public import KineticRiesz.Pro.MainCTailPair
public import KineticRiesz.Impl.LaneC.PropGradientFineEnv

/-! Spatial L¹ estimates and score identities for the difference between the
centered force and the uncentered endpoint in line 2882. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem dyad_field_abs (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hαs : 1 + s ≤ alpha d e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ x : Pos d,
      ∫⁻ y, ‖Kr K χ r (x-y.1)‖ₑ ∂densMeas (f t) ≤
        ENNReal.ofReal (C * r ^ rho d e) := by
  obtain ⟨Ck,hCk,hKr⟩ := lintegral_norm_Kr_le hd hs hKb hχ hαs
  obtain ⟨Ce,_,hCe,_,henv⟩ := envelope_L1_Linfty hw
  obtain ⟨m,hmm,hmi,hm0,hmint,hmdom⟩ := henv 0 le_rfl
  obtain ⟨Cf0,hCf⟩ := hsol.weighted
  let Cf := max Cf0 0
  have hCf0 : 0 ≤ Cf := le_max_right _ _
  have hmL : ∫⁻ v, ENNReal.ofReal (Cf * m v) ≤ ENNReal.ofReal (Cf * Ce) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hmi.const_mul Cf)
      (Eventually.of_forall fun v => mul_nonneg hCf0 (hm0 v).1), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by simpa using hmint) hCf0)
  refine ⟨Ck*(Cf*Ce),by positivity,?_⟩
  intro t ht r hR x
  have hk : Measurable (fun y => ‖Kr K χ r y‖ₑ) :=
    (Kr_continuous hχ hK2.continuousOn hR.1).measurable.enorm
  rw [densMeas,lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ ≤ ∫⁻ y : Phase d, ‖Kr K χ r (x-y.1)‖ₑ * ENNReal.ofReal (Cf * m y.2) := by
      refine lintegral_mono fun y => ?_
      simp only [Pi.mul_apply]
      rw [mul_comm]
      have hdom : shearWeight w t y ≤ m y.2 := hmdom t y.1 y.2 y.2 (by simp)
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (((hCf t ht).1 y).trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le).trans
          (mul_le_mul_of_nonneg_left hdom hCf0)))) _
    _ = (∫⁻ v, ‖Kr K χ r v‖ₑ) * ∫⁻ v, ENNReal.ofReal (Cf * m v) := by
      rw [Measure.volume_eq_prod]
      rw [lintegral_prod_mul (show AEMeasurable (fun v : Pos d => ‖Kr K χ r (x - v)‖ₑ) volume from
        (hk.comp (measurable_const.sub measurable_id)).aemeasurable)
        (show Measurable (fun v => ENNReal.ofReal (Cf*m v)) from (measurable_const.mul hmm).ennreal_ofReal).aemeasurable,
        KineticRiesz.Impl.LaneC.PairFlow.lintegral_sub_left_eq_self' hk x]
    _ ≤ _ := by
      rw [mul_right_comm,ENNReal.ofReal_mul (by have := hR.1;positivity)]
      simp_rw [← ofReal_norm]
      exact mul_le_mul' (hKr r hR) hmL

lemma velocity_inner {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g) (h0 : ∀ z, 0 ≤ g z)
    (z : Phase d) (v : Pos d) :
    inner ℝ (velScore g z) v = fderiv ℝ g z (0,v) / g z := by
  rcases (h0 z).eq_or_lt with h|h
  · rw [velScore,if_neg (not_lt.mpr h.ge),← h,inner_zero_left,div_zero]
  rw [velScore,if_pos h, real_inner_smul_left,ScoreBounds.gradient_eq_velGradCLM
    (hg.differentiable one_ne_zero),ScoreBounds.velGradCLM_apply,
    InnerProductSpace.toDual_symm_apply,div_eq_inv_mul]
  rfl

lemma deletedVelocity_meas {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g) : Measurable (velScore g) := by
  unfold velScore
  simp_rw [ScoreBounds.gradient_eq_velGradCLM (hg.differentiable one_ne_zero)]
  exact Measurable.ite (measurableSet_lt measurable_const hg.continuous.measurable)
    (hg.continuous.measurable.inv.smul ((ScoreBounds.velGradCLM d).continuous.measurable.comp
      (hg.continuous_fderiv one_ne_zero).measurable)) measurable_const

end KineticRiesz.Pro.MainC
