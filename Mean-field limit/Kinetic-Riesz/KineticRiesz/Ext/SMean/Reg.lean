module
public import KineticRiesz.Ext.SF14.ScoreFree
public import KineticRiesz.Ext.KRTagMoment.Force
public import KineticRiesz.Ext.KRIBP.Velocity
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct.CenterVel

variable {d : ℕ} {K : Pos d → Pos d} {ρ : Phase d → ℝ}
  {B b : Phase d → Phase d → Pos d} {L : ℝ≥0} {C : ℝ}

theorem integral_dens (hρ : IsProbDensity ρ) (g : Phase d → Pos d) :
    ∫ y, g y ∂densMeas ρ = ∫ y, ρ y • g y := by
  unfold densMeas
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρ.2.1.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [ENNReal.toReal_ofReal (hρ.1 y)])

theorem center_regular (hρ : IsProbDensity ρ) (hB : LipschitzWith L (Function.uncurry B))
    (hbd : ∀ z z', ‖B z z'‖ ≤ C) :
    let b := centerSecond ρ B
    LipschitzWith (L+L) (Function.uncurry b) ∧
    (∀ x y, ‖b x y‖ ≤ C + C) ∧ (∀ x, ∫ y, ρ y • b x y = 0) := by
  intro b
  let μ := densMeas ρ
  have : IsProbabilityMeasure μ := prob hρ
  let m (x : Phase d) := ∫ y, B x y ∂μ
  have hi (x) : Integrable (B x) μ := (integrable_const C).mono'
    (hB.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun y => hbd _ _)
  have he : b = fun x y => B x y - m x := by
    funext x y
    exact congrArg (B x y - ·) (integral_dens hρ (B x)).symm
  rw [he]
  refine ⟨?_,?_,?_⟩
  · apply hB.sub
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (m x.1) (m y.1) ≤ _
    rw [dist_eq_norm, show m x.1 - m y.1 = _ from (integral_sub (hi x.1) (hi y.1)).symm]
    refine (norm_integral_le_of_norm_le_const (C := (L:ℝ) * dist x y)
      (ae_of_all _ fun z => ?_)).trans (le_of_eq ?_)
    · rw [← dist_eq_norm]
      refine (hB.dist_le_mul (x.1,z) (y.1,z)).trans ?_
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,show dist x y = max (dist x.1 y.1) (dist x.2 y.2) from Prod.dist_eq]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) L.coe_nonneg
    · simp
  · intro x y
    refine (norm_sub_le _ _).trans (add_le_add (hbd x y) ?_)
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ (hbd x))
  · intro x
    rw [← integral_dens hρ,integral_sub (hi x) (integrable_const _),integral_const]
    simp [m,μ]

theorem velPair_bound (hb : LipschitzWith L (Function.uncurry b)) (x y : Phase d) :
    ‖velPairFDeriv b x y‖ ≤ L := by
  have hl : LipschitzWith L (slice b (x.1,y.1)) := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    simpa only [slice, Function.uncurry, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
      hb.dist_le_mul ((x.1,v.1),(y.1,v.2)) ((x.1,w.1),(y.1,w.2))
  exact norm_fderiv_le_of_lipschitz ℝ hl

theorem center_derivative_zero (hρ : IsProbDensity ρ)
    (hb : LipschitzWith L (Function.uncurry b)) (hbd : ∀ z z', ‖b z z'‖ ≤ C)
    (hc : ∀ x, ∫ y, ρ y • b x y = 0)
    (hm : Measurable (Function.uncurry (velPairFDeriv b))) (x : Phase d)
    (hd : ∀ᵐ y ∂densMeas ρ, DifferentiableAt ℝ (slice b (x.1, y.1)) (x.2,y.2))
    (c : Pos d) :
    (∫ y, velPairFDeriv b x y (c,0) ∂densMeas ρ) = 0 := by
  have H := derivative_mean hρ hb hbd hm (x,x) hd
  simp only [hc] at H
  have he : mean (densMeas ρ) (Function.uncurry (velPairFDeriv b)) (x,x) = 0 :=
    H.unique (hasFDerivAt_const _ _)
  have : IsProbabilityMeasure (densMeas ρ) := prob hρ
  have hi : Integrable (fun y => (velPairFDeriv b x y).comp (P d)) (densMeas ρ) := by
    refine (integrable_const (L:ℝ)).mono'
      (((meas_comp_P hm).comp measurable_prodMk_left).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    exact ((velPairFDeriv b x y).opNorm_comp_le (P d)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_P d)).trans (velPair_bound hb x y))
  exact (ContinuousLinearMap.integral_apply hi (c,0)).symm.trans
    (congrArg (fun F : D d => F (c,0)) he)
#print axioms center_derivative_zero
end KineticRiesz.Pro.Tagged
