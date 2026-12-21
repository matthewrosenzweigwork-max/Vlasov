module
public import KineticRiesz.Ext.SF14.ScoreFree
public import KineticRiesz.Ext.KRTagMoment.Force
public import KineticRiesz.Ext.KRIBP.Velocity
public import KineticRiesz.Impl.LaneA.KernelGradBound
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct.CenterVel

variable {d : ℕ} {K : Pos d → Pos d} {ρ : Phase d → ℝ}
  {B b : Phase d → Phase d → Pos d} {L : ℝ≥0} {C : ℝ}

def driftGrad (K : Pos d → Pos d) (ρ : Phase d → ℝ) (z y : Phase d) :=
  fderiv ℝ ρ y (0,drift K ρ y z)

variable {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d}

theorem grad_mass (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ W : ℝ≥0∞, W ≠ ⊤ ∧ ∀ t ∈ Icc (0:ℝ) T, ∫⁻ y, ‖fderiv ℝ (f t) y‖ₑ ≤ W := by
  obtain ⟨C,hC⟩ := hsol.weighted
  refine ⟨ENNReal.ofReal C * ∫⁻ v : Pos d, ∫⁻ y : Pos d, ENNReal.ofReal (w (y,v)),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (LaneA.lintegral_weight_ne_top hw),fun t ht => ?_⟩
  have hm : Measurable (fun p : Phase d => ENNReal.ofReal (w (p.1 - t • p.2,p.2))) :=
    ENNReal.measurable_ofReal.comp (hw.2.1.continuous.comp (by fun_prop)).measurable
  refine le_trans (b := ∫⁻ p : Phase d, ENNReal.ofReal C *
    ENNReal.ofReal (w (p.1 - t • p.2,p.2))) (lintegral_mono fun p => ?_) ?_
  · rw [← ofReal_norm, ← ENNReal.ofReal_mul' (hw.1 _).le]
    exact ENNReal.ofReal_le_ofReal ((hC t ht).2.1 p)
  · rw [lintegral_const_mul _ hm,Measure.volume_eq_prod,lintegral_prod_symm' _ hm]
    exact le_of_eq (congrArg (ENNReal.ofReal C * ·) (lintegral_congr fun v =>
      lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (w (y,v))) (t • v)))

theorem drift_grad_bound (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0:ℝ) T, IsProbDensity (f t) →
      Integrable (fderiv ℝ (f t)) ∧
      Measurable (Function.uncurry (driftGrad K (f t))) ∧
      (∀ z, Integrable (driftGrad K (f t) z) ∧ (∫ y, ‖driftGrad K (f t) z y‖) ≤ B) ∧
      (∀ z, Integrable (fun y => drift K (f t) y z) (densMeas (f t))) := by
  obtain ⟨W,hW,hgrad⟩ := grad_mass hw hsol
  obtain ⟨M,hM⟩ := LaneA.kernelGradBound hd hK2 hs hKb hr hw hsol
  obtain ⟨A,hA⟩ := Impl.LaneE.Criterion.force_bounds hd hs hK2 hKb hr hw T.2 hsol
  let B : ℝ≥0∞ := (M:ℝ≥0∞) + (A:ℝ≥0∞) * W
  have hB : B ≠ ∞ := by unfold B; finiteness
  refine ⟨B.toReal, ENNReal.toReal_nonneg, fun t ht hρ => ?_⟩
  let ρ := f t
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hfd := (hsol.regular t ht).1.continuous_fderiv one_ne_zero
  obtain ⟨hF,hFl⟩ := hA t ht
  have hg : Measurable (Function.uncurry (driftGrad K ρ)) := by
    have h1 := hfd.stronglyMeasurable.comp_measurable
      (measurable_snd : Measurable (Prod.snd : Phase d × Phase d → Phase d))
    have h2 : StronglyMeasurable fun p : Phase d × Phase d =>
        ((0:Pos d),drift K ρ p.2 p.1) :=
      (measurable_const.prodMk ((hKm.comp
        ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst))).sub
        (hFl.continuous.measurable.comp (measurable_fst.comp measurable_snd)))).stronglyMeasurable
    exact ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      (h1.prodMk h2)).measurable
  refine ⟨⟨hfd.aestronglyMeasurable,(hgrad t ht).trans_lt (lt_top_iff_ne_top.mpr hW)⟩,hg,?_,?_⟩
  · intro z
    have hm : Measurable (driftGrad K ρ z) := hg.comp measurable_prodMk_left
    have hb : ∫⁻ y, ‖driftGrad K ρ z y‖ₑ ≤ B := by
      refine le_trans (b := ∫⁻ y, ‖K (y.1-z.1)‖ₑ * ‖fderiv ℝ ρ y‖ₑ +
        A * ‖fderiv ℝ ρ y‖ₑ) (lintegral_mono fun y => ?_) ?_
      · dsimp only [driftGrad]
        rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_coe_nnreal,
          ← add_mul,← ENNReal.ofReal_add (norm_nonneg _) A.coe_nonneg,
          ← ENNReal.ofReal_mul (add_nonneg (norm_nonneg _) A.coe_nonneg)]
        apply ENNReal.ofReal_le_ofReal
        refine ((fderiv ℝ ρ y).le_opNorm _).trans ?_
        rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add le_rfl (hF y.1))) (norm_nonneg _)
      · have hdw : Measurable (fun y => (A:ℝ≥0∞) * ‖fderiv ℝ ρ y‖ₑ) := measurable_const.mul hfd.measurable.enorm
        rw [lintegral_add_right _ hdw,
          lintegral_const_mul _ hfd.measurable.enorm]
        exact add_le_add (hM t ht z.1) (mul_le_mul_right (hgrad t ht) _)
    refine ⟨⟨hm.aestronglyMeasurable,hb.trans_lt (lt_top_iff_ne_top.mpr hB)⟩,?_⟩
    rw [integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable]
    exact ENNReal.toReal_mono hB hb
  · intro z
    have : IsProbabilityMeasure (densMeas ρ) := prob hρ
    apply Integrable.sub
    · obtain ⟨C,hC⟩ := hsol.weighted
      obtain ⟨R,hR⟩ := LaneA.kernel_bound_of_ae_le (T := T) hd hK2 hKb hr hw
        (fun a y => ENNReal.ofReal (f a y)) C (fun a ha => ae_of_all _ fun y =>
          ENNReal.ofReal_le_ofReal ((hC a ha).1 y))
      have hme : Measurable (fun y : Phase d => K (y.1-z.1)) :=
        hKm.comp (measurable_fst.sub_const _)
      refine ⟨hme.aestronglyMeasurable,?_⟩
      rw [HasFiniteIntegral, densMeas,lintegral_withDensity_eq_lintegral_mul _
        (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal hme.enorm]
      simpa only [Pi.mul_apply,mul_comm] using (hR t ht z.1).trans_lt ENNReal.coe_lt_top
    · exact (integrable_const (A:ℝ)).mono'
        (hFl.continuous.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun y => hF y.1)
#print axioms drift_grad_bound
end KineticRiesz.Pro.Tagged
