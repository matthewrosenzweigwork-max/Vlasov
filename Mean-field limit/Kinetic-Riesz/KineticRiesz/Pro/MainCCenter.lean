module
public import KineticRiesz.Pro.MainCLip
public import KineticRiesz.Impl.LaneC.PropGradientFineMean
public import KineticRiesz.Impl.LaneC.LemFieldderCentered
public import KineticRiesz.Impl.LaneC.LemFieldderLpW
public import KineticRiesz.Impl.LaneE.CriterionPathMoment
public import KineticRiesz.Impl.LaneE.CriterionNormalizationTV
public import KineticRiesz.Frozen.LaneB.LemStats

/-! Both conditional means of the score-contracted force, including the singular range. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneE.Criterion
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.PropGradientAux
variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem measurable_fluct {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hK : Measurable K) (hF : Measurable (vlasovForce K g)) :
    Measurable (Function.uncurry (fluct K g)) := by
  have hc : Continuous (Function.uncurry fun (L : Phase d →L[ℝ] ℝ) (z : Phase d) => L z) :=
    isBoundedBilinearMap_apply.continuous
  exact (hc.measurable.comp (((hg.continuous_fderiv one_ne_zero).measurable.comp
    measurable_fst).prodMk (measurable_const.prodMk ((hK.comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).sub
        (hF.comp (measurable_fst.comp measurable_fst)))))).div
          (hg.continuous.measurable.comp measurable_fst)

theorem integral_fluct_left {g : Phase d → ℝ}
    (hg : ContDiff ℝ 1 g) (hgp : IsProbDensity g) (y : Phase d)
    (hI : Integrable (fun z => fluct K g z y) (densMeas g)) :
    ∫ z, fluct K g z y ∂densMeas g = 0 := by
  let c : Pos d → Pos d := fun x => K (x - y.1) - vlasovForce K g x
  let F : Phase d → ℝ := fun z => fderiv ℝ g z (0, c z.1)
  have hfin : ∀ᵐ z ∂(volume : Measure (Phase d)), ENNReal.ofReal (g z) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have eq : (fun z => (ENNReal.ofReal (g z)).toReal • fluct K g z y) = F := by
    funext z
    rw [ENNReal.toReal_ofReal (hgp.1 z), smul_eq_mul, fluct]
    by_cases h : g z = 0
    · simp [F, h, Glaeser.fderiv_eq_zero_of_nonneg hgp.1 h]
    exact mul_div_cancel₀ _ h
  have hm := hg.continuous.measurable.ennreal_ofReal
  rw [densMeas, integrable_withDensity_iff_integrable_smul' hm hfin, eq] at hI
  rw [densMeas, integral_withDensity_eq_integral_toReal_smul hm hfin, eq]
  have hgi := hgp.2.1
  rw [Measure.volume_eq_prod] at hI hgi ⊢
  rw [integral_prod F hI]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hI.prod_right_ae, hgi.prod_right_ae] with x h1 h2
  exact integral_fderiv_partial_eq_zero (hg.differentiable one_ne_zero) x (c x) h2 h1

theorem integral_fluct_right {g : Phase d → ℝ}
    (z : Phase d) (hI : Integrable (fun y : Phase d =>
      K (z.1 - y.1) - vlasovForce K g z.1) (densMeas g))
    (hm : ∫ y, (K (z.1 - y.1) - vlasovForce K g z.1) ∂densMeas g = 0) :
    ∫ y, fluct K g z y ∂densMeas g = 0 := by
  let A := (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  change ∫ y, A (K (z.1 - y.1) - vlasovForce K g z.1) / g z ∂densMeas g = 0
  rw [integral_div, A.integral_comp_comm hI, hm, map_zero, zero_div]

theorem fluct_centered {T : ℝ}
    (hf₀ : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hI : Integrable (Function.uncurry (fluct K (f t)))
      ((densMeas (f t)).prod (densMeas (f t)))) :
    IsCentered (densMeas (f t)) (densMeas (f t)) (fluct K (f t)) := by
  haveI hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  refine ⟨hI, Eventually.of_forall fun z => ?_, ?_⟩
  · obtain ⟨hi,h⟩ := kernel_integral_densMeas hsol ht z.1
    apply integral_fluct_right z (hi.sub (integrable_const _))
    rw [integral_sub hi (integrable_const _), h, integral_const, probReal_univ, one_smul, sub_self]
  · filter_upwards [hI.prod_left_ae] with y hy
    exact integral_fluct_left (hsol.regular t ht).1
      (isProbDensity_of_continuous (hsol.regular t ht).1.continuous (hsol.nonneg t ht) hμ) y hy

#print axioms fluct_centered
end KineticRiesz.Pro.MainC
