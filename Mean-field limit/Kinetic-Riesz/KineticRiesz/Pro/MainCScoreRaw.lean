module
public import KineticRiesz.Pro.MainCEndpoint
public import KineticRiesz.Impl.LaneC.PropGradientFineEnv
public import KineticRiesz.Impl.LaneC.LemFieldderScore

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

open ScoreBounds

theorem score_meas {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g) :
    Measurable (velScore g) := by
  have hdiff := hg.differentiable one_ne_zero
  unfold velScore
  simp_rw [gradient_eq_velGradCLM hdiff]
  exact Measurable.ite (measurableSet_lt measurable_const hg.continuous.measurable)
    (hg.continuous.measurable.inv.smul ((velGradCLM d).measurable.comp
    (hg.continuous_fderiv one_ne_zero).measurable)) measurable_const

theorem score_le {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hn : ∀ z, 0 ≤ g z) (z : Phase d) : ‖velScore g z‖ ≤ ‖fderiv ℝ g z‖ / g z := by
  unfold velScore
  split
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hn _)), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (norm_gradient_le (hg.differentiable one_ne_zero) z) (hn _)
  · rw [norm_zero]
    exact div_nonneg (norm_nonneg _) (hn _)

theorem score_inner {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hn : ∀ z, 0 ≤ g z) (z : Phase d) (v : Pos d) :
    inner ℝ v (velScore g z) = fderiv ℝ g z (0,v) / g z := by
  unfold velScore
  split
  next h =>
    rw [inner_smul_right, real_inner_comm,
      gradient_eq_velGradCLM (hg.differentiable one_ne_zero), velGradCLM_apply,
      InnerProductSpace.toDual_symm_apply, ← div_eq_inv_mul]
    rfl
  next h => simp [le_antisymm (not_lt.mp h) (hn z)]

noncomputable def scoreR (K : Pos d → Pos d) (g : Phase d → ℝ) (U : Phase d → Pos d)
    (z y : Phase d) := inner ℝ (K (z.1-y.1) - vlasovForce K g z.1) (U z)

theorem fluct_eq_scoreR {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hn : ∀ z, 0 ≤ g z) (K : Pos d → Pos d) :
    fluct K g = scoreR K g (velScore g) := by
  funext z y
  exact (score_inner hg hn z _).symm

theorem integral_inner_force {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hn : ∀ z, 0 ≤ g z) (hk : Measurable K) [IsProbabilityMeasure (densMeas g)]
    (x : Pos d) {B : ℝ} (hB : ∀ y, ‖K y‖ ≤ B) (u : Pos d) :
    ∫ y, inner ℝ (K (x-y.1)) u ∂densMeas g = inner ℝ (vlasovForce K g x) u := by
  have hi : Integrable (fun y : Phase d => K (x-y.1)) (densMeas g) :=
    Integrable.of_bound (hk.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable B
      (Eventually.of_forall fun _ => hB _)
  have he : vlasovForce K g x = ∫ y, K (x-y.1) ∂densMeas g := by
    rw [densMeas, integral_withDensity_eq_integral_toReal_smul
      hg.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    unfold vlasovForce
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [ENNReal.toReal_ofReal (hn z)])
  rw [he, real_inner_comm u _, ← integral_inner hi]
  exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)

theorem scoreR_norm {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hn : ∀ z, 0 ≤ g z) (hk : Measurable K) [IsProbabilityMeasure (densMeas g)]
    {B : ℝ} (hB : ∀ y, ‖K y‖ ≤ B) {U : Phase d → Pos d} (hU : Measurable U) :
    eLpNorm (Function.uncurry (scoreR K g U)) 2 ((densMeas g).prod (densMeas g)) ≤
    2 * eLpNorm (fun p : Phase d × Phase d => inner ℝ (K (p.1.1-p.2.1)) (U p.1))
      2 ((densMeas g).prod (densMeas g)) := by
  let V := fun p : Phase d × Phase d => inner ℝ (K (p.1.1-p.2.1)) (U p.1)
  have hm : Measurable V := (hk.comp ((measurable_fst.comp measurable_fst).sub
    (measurable_fst.comp measurable_snd))).inner (hU.comp measurable_fst)
  let J := fun x : Phase d => ∫ y, V (x,y) ∂densMeas g
  have hJ : Measurable J := hm.stronglyMeasurable.integral_prod_right'.measurable
  have he : Function.uncurry (scoreR K g U) = V - J ∘ Prod.fst := by
    funext p
    simp only [Function.uncurry,scoreR,Pi.sub_apply,Function.comp_apply,J,V,inner_sub_left]
    rw [integral_inner_force hg hn hk _ hB]
  rw [he]
  refine (eLpNorm_sub_le (by norm_num)).trans ?_
  rw [two_mul,eLpNorm_comp_measurePreserving hJ.aestronglyMeasurable measurePreserving_fst]
  exact add_le_add le_rfl (eLpNorm_integral_right_le (g := fun x y => V (x,y)) hm.stronglyMeasurable)

#print axioms scoreR_norm
end KineticRiesz.Pro.MainC
