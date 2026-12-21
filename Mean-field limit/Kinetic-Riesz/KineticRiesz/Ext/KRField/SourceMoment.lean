module

public import KineticRiesz.Ext.KRField.Moments
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneE.CriterionNormalizationTV
public import KineticRiesz.Impl.LaneE.CriterionC4
public import KineticRiesz.Frozen.LaneE.LinSource
public import KineticRiesz.Frozen.Shared.IsVlasovTwoTimeFlowOn

/-! Source moment from LaneA.kernelGradBound (manuscript lines 3244–3252)
and the variance estimate for the frozen initial fluctuation. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

theorem source_moment (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (_hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ g : Phase d → ℝ, ContDiff ℝ 1 g →
      (∀ x, |g x| ≤ 1) → ∀ N,
      eLpNorm (initFluct (f t) N (linSource K (f t) g)) 2 (prodLaw (f t) N) ≤ B := by
  obtain ⟨C,hC⟩ := LaneA.kernelGradBound hd hK2 hs hKb hr hw hsol
  refine ⟨C, ENNReal.coe_ne_top, fun t ht g hg hb N => ?_⟩
  have hp : IsProbabilityMeasure (densMeas (f t)) := densMeas_isProbabilityMeasure_of_sol hf hsol ht
  have hft := isProbDensity_of_continuous (hsol.regular _ ht).1.continuous (hsol.nonneg _ ht) hp
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hfd := (hsol.regular t ht).1.continuous_fderiv one_ne_zero
  let F := fun z y : Phase d => fderiv ℝ (f t) y (0,K (y.1 - z.1)) * g y
  have hfm : Measurable (Function.uncurry F) := by
    have h1 := hfd.stronglyMeasurable.comp_measurable
      (measurable_snd : Measurable (Prod.snd : Phase d × Phase d → Phase d))
    have h2 : StronglyMeasurable fun p : Phase d × Phase d =>
        ((0:Pos d),K (p.2.1 - p.1.1)) := by
      exact (measurable_const.prodMk (hKm.comp
        ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst)))).stronglyMeasurable
    have h3 := (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable (h1.prodMk h2)
    exact h3.measurable.mul (hg.continuous.measurable.comp measurable_snd)
  let U := linSource K (f t) g
  have hm : Measurable U := (hfm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg
  have hU (z : Phase d) : ‖U z‖ₑ ≤ C := by
    change ‖-(∫ y, F z y)‖ₑ ≤ _
    rw [enorm_neg]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (lintegral_mono ?_) (hC t ht z.1))
    intro y
    have h : ‖fderiv ℝ (f t) y (0,K (y.1-z.1))‖ ≤
        ‖fderiv ℝ (f t) y‖ * ‖K (y.1-z.1)‖ := by
      refine ((fderiv ℝ (f t) y).le_opNorm _).trans (le_of_eq ?_)
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    dsimp only
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold F
    rw [norm_mul,mul_comm ‖K _‖]
    exact (mul_le_of_le_one_right (norm_nonneg _) (show ‖g y‖ ≤ 1 from hb y)).trans h
  have hl : eLpNorm U 2 (densMeas (f t)) ≤ C := by
    have hh (z) : ‖U z‖ ≤ (C:ℝ) := by
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hU z)
    simpa using eLpNorm_le_of_ae_bound (p := 2) (μ := densMeas (f t))
      hm.aestronglyMeasurable (Eventually.of_forall hh)
  have him : Measurable (initFluct (f t) N U) := by unfold initFluct; fun_prop
  have hL : MemLp U 2 (densMeas (f t)) := hl.trans_lt ENNReal.coe_lt_top
  have he (x : ℝ≥0∞) : (x ^ 2) ^ (1/2:ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [← he (eLpNorm (initFluct (f t) N U) 2 (prodLaw (f t) N)), ← he (C : ℝ≥0∞)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [← Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ him.aestronglyMeasurable]
  exact (initFluct_second_le hft hm hL N).trans
    (pow_le_pow_left₀ bot_le hl _)

#print axioms source_moment
end KineticRiesz.Pro.Fluct
