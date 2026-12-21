module
public import KineticRiesz.Ext.KRTagMoment.Vector
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set KineticRiesz.Impl.LaneB.LemStats
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {N d : ℕ} {G : E → E → E → Pos d} {p : ℝ}

def cutoffMean (μ : Measure E) (G : E → E → E → Pos d) (x z : E) := ∫ y, G x y z ∂μ

def cutoffRest (μ : Measure E) (G : E → E → E → Pos d) (x y z : E) :=
  G x y z - cutoffMean μ G x z

theorem cutoffMean_Lp (hG : Integrable (triple G) (μ.prod (μ.prod μ))) (hp : 1 ≤ p) :
    eLpNorm (Function.uncurry (cutoffMean μ G)) (ENNReal.ofReal p) (μ.prod μ) ≤
      eLpNorm (triple G) (ENNReal.ofReal p) (μ.prod (μ.prod μ)) := by
  let W (w : (E × E) × E) := G w.1.1 w.2 w.1.2
  have hW : Integrable W ((μ.prod μ).prod μ) :=
    (triple_second μ).integrable_comp_of_integrable hG
  have hm : Integrable (Function.uncurry (cutoffMean μ G)) (μ.prod μ) := hW.integral_prod_left
  have hp0 : 0 < p := by linarith
  have h1 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have he : eLpNorm W (ENNReal.ofReal p) ((μ.prod μ).prod μ) =
      eLpNorm (triple G) (ENNReal.ofReal p) (μ.prod (μ.prod μ)) :=
    eLpNorm_comp_measurePreserving hG.aestronglyMeasurable (triple_second μ)
  rw [← he,eLpNorm_eq_lintegral_rpow_enorm_toReal h1 ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h1 ENNReal.ofReal_ne_top hW.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le,lintegral_prod _ (hW.aestronglyMeasurable.aemeasurable.enorm.pow_const p)]
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [hW.prod_right_ae] with q hq
  exact (ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm (fun y => W (q,y))) hp0.le).trans
    (by simpa using lintegral_rpow_jensen μ (fun y => ‖W (q,y)‖) hq.aestronglyMeasurable.norm p hp)

theorem cutoffMean_zero (hG : Integrable (triple G) (μ.prod (μ.prod μ)))
    (hc : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 q.2 z ∂μ = 0) :
    ∀ᵐ x ∂μ, ∫ z, cutoffMean μ G x z ∂μ = 0 := by
  filter_upwards [hG.prod_right_ae,Measure.ae_ae_of_ae_prod hc] with x hx hc
  change Integrable (fun q : E × E => G x q.1 q.2) (μ.prod μ) at hx
  unfold cutoffMean
  rw [← integral_integral_swap hx]
  exact integral_eq_zero_of_ae hc

theorem cutoffRest_bound (hG : Integrable (triple G) (μ.prod (μ.prod μ)))
    (hc : ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 q.2 z ∂μ = 0) (hp : 1 ≤ p) :
    Integrable (triple (cutoffRest μ G)) (μ.prod (μ.prod μ)) ∧
    (∀ᵐ q ∂(μ.prod μ), ∫ z, cutoffRest μ G q.1 z q.2 ∂μ = 0) ∧
    (∀ᵐ q ∂(μ.prod μ), ∫ z, cutoffRest μ G q.1 q.2 z ∂μ = 0) ∧
    eLpNorm (triple (cutoffRest μ G)) (ENNReal.ofReal p) (μ.prod (μ.prod μ)) ≤
      2 * eLpNorm (triple G) (ENNReal.ofReal p) (μ.prod (μ.prod μ)) := by
  have hW := (triple_second μ).integrable_comp_of_integrable hG
  have hi : Integrable (Function.uncurry (cutoffMean μ G)) (μ.prod μ) := hW.integral_prod_left
  let F (r : E × E × E) := (r.1,r.2.2)
  have hF : MeasurePreserving F (μ.prod (μ.prod μ)) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod measurePreserving_snd
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  refine ⟨hG.sub (hF.integrable_comp_of_integrable hi),?_,?_,?_⟩
  · filter_upwards [hW.prod_right_ae] with q hq
    change Integrable (fun z => G q.1 z q.2) μ at hq
    unfold cutoffRest cutoffMean
    rw [integral_sub hq (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  · have hlast := (triple_last μ).integrable_comp_of_integrable hG
    filter_upwards [hlast.prod_right_ae,hc,
      Measure.quasiMeasurePreserving_fst.ae (hi.prod_right_ae.and (cutoffMean_zero hG hc))]
      with q hq hx hy
    change Integrable (fun z => G q.1 q.2 z) μ at hq
    unfold cutoffRest
    change Integrable (cutoffMean μ G q.1) μ ∧ ∫ z, cutoffMean μ G q.1 z ∂μ = 0 at hy
    rw [integral_sub hq hy.1,hx,hy.2,sub_zero]
  · change eLpNorm (triple G - Function.uncurry (cutoffMean μ G) ∘ F) _ _ ≤ _
    refine (eLpNorm_sub_le h1).trans ?_
    rw [two_mul,eLpNorm_comp_measurePreserving hi.aestronglyMeasurable hF]
    exact add_le_add le_rfl (cutoffMean_Lp hG hp)

#print axioms cutoffRest_bound
end KineticRiesz.Pro.Tagged
