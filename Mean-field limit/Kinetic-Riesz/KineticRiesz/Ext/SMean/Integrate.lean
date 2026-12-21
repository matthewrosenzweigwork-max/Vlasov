module
public import KineticRiesz.Ext.SMean.Grad
public import KineticRiesz.Ext.SMean.Reg
public import KineticRiesz.Ext.KRTag.Direction
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct.CenterVel

variable {d : ℕ} {K : Pos d → Pos d} {ρ : Phase d → ℝ}
  {B b : Phase d → Phase d → Pos d} {L : ℝ≥0} {C : ℝ}

private theorem integrate_velocity (hρ : IsProbDensity ρ) (hr : ContDiff ℝ 1 ρ)
    (hi : Integrable (fderiv ℝ ρ))
    (hb : LipschitzWith L (Function.uncurry b)) (hbd : ∀ z z', ‖b z z'‖ ≤ C)
    (x z : Phase d) (hg : Integrable (driftGrad K ρ z))
    (hI : Integrable (fun y => ρ y • fderiv ℝ (fun v => b x (y.1,v)) y.2 (drift K ρ y z))) :
    (∫ y, ρ y • fderiv ℝ (fun v => b x (y.1,v)) y.2 (drift K ρ y z)) =
      -(∫ y, driftGrad K ρ z y • b x y) := by
  have hJ := hg.smul_bdd C
    (show AEStronglyMeasurable (b x) volume from
      (hb.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ (hbd x))
  refine (integral_prod _ hI).trans (Eq.trans ?_ (congrArg Neg.neg (integral_prod _ hJ).symm))
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [hρ.2.1.prod_right_ae,hi.prod_right_ae] with a ha ha'
  have hv : ContDiff ℝ 1 (fun v => ρ (a,v)) := hr.comp (contDiff_const.prodMk contDiff_id)
  have hl : LipschitzWith L (fun v => b x (a,v)) := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    simpa only [Function.uncurry,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      using hb.dist_le_mul (x,(a,v)) (x,(a,w))
  have hi' : Integrable (fderiv ℝ (fun v => ρ (a,v))) := by
    refine ha'.norm.mono' (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c => ?_
    rw [Fluct.velocity_fderiv (hr.differentiable one_ne_zero)]
    simpa [Prod.norm_def] using (fderiv ℝ ρ (a,v)).le_opNorm (0,c)
  have h := ibp_direction _ _ (drift K ρ (a,0) z) hv hl (fun v => hbd x (a,v)) ha hi'
  simp only [Fluct.velocity_fderiv (hr.differentiable one_ne_zero)] at h
  exact h

theorem projected_identity (hρ : IsProbDensity ρ) (hr : ContDiff ℝ 1 ρ)
    (hi : Integrable (fderiv ℝ ρ))
    (hb : LipschitzWith L (Function.uncurry b)) (hbd : ∀ z z', ‖b z z'‖ ≤ C)
    (hc : ∀ x, ∫ y, ρ y • b x y = 0)
    (hg : ∀ z, Integrable (driftGrad K ρ z))
    (hk : ∀ z, Integrable (fun y => drift K ρ y z) (densMeas ρ)) :
    let μ := densMeas ρ
    Function.uncurry (cutoffMean μ (kick K ρ b)) =ᵐ[μ.prod μ]
      (fun p : Phase d × Phase d => -(∫ y, driftGrad K ρ p.2 y • b p.1 y)) := by
  intro μ
  have : IsProbabilityMeasure μ := prob hρ
  obtain ⟨hm,hd⟩ := reg hb (μ := μ) (withDensity_absolutelyContinuous _ _)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hd)] with p hx
  obtain ⟨x,z⟩ := p
  let F (y : Phase d) := velPairFDeriv b x y
  let c := drift K ρ x z
  let G (y : Phase d) := F y (c,0)
  let H (y : Phase d) := F y (0,drift K ρ y z)
  have hF : StronglyMeasurable F := (hm.comp measurable_prodMk_left).stronglyMeasurable
  have hG : Integrable G μ := by
    refine (integrable_const ((L:ℝ)*‖(c,(0:Pos d))‖)).mono'
      ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        (hF.prodMk stronglyMeasurable_const)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    exact ((F y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (velPair_bound hb x y) (norm_nonneg _))
  have hH : Integrable H μ := by
    have hi' := hk z
    have hm' : AEStronglyMeasurable (fun y => ((0:Pos d),drift K ρ y z)) μ :=
      aestronglyMeasurable_const.prodMk hi'.aestronglyMeasurable
    refine (hi'.norm.const_mul (L:ℝ)).mono'
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hF.aestronglyMeasurable.prodMk hm')) (ae_of_all _ fun y => ?_)
    refine ((F y).le_opNorm _).trans ?_
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (velPair_bound hb x y) (norm_nonneg _)
  have hzero : (∫ y, G y ∂μ) = 0 := center_derivative_zero hρ hb hbd hc hm x hx c
  let U (y : Phase d) := fderiv ℝ (fun v => b x (y.1,v)) y.2 (drift K ρ y z)
  have hU : H =ᵐ[μ] U := by
    filter_upwards [hx] with y hy
    have hy' : HasFDerivAt (fun v => b x (y.1,v))
        ((F y).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) y.2 :=
      hy.hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right x.2 y.2)
    unfold U
    rw [hy'.fderiv]
    rfl
  have hiU := (integrable_withDensity_iff_integrable_smul₀'
    hρ.2.1.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp
    (hH.congr hU)
  have he : (fun y => kick K ρ b x y z) = fun y => G y + H y := by
    funext y
    unfold G H
    rw [← map_add]
    simp [F,c,kick]
  change ∫ y, kick K ρ b x y z ∂μ = _
  rw [he,integral_add hG hH,hzero,zero_add,integral_congr_ae hU,integral_dens hρ]
  exact integrate_velocity hρ hr hi hb hbd x z (hg z) (hiU.congr (ae_of_all _ fun y => by
    simp only [ENNReal.toReal_ofReal (hρ.1 y),U]))
#print axioms projected_identity
end KineticRiesz.Pro.Tagged
