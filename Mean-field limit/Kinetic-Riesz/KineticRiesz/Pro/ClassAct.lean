module
public import KineticRiesz.Pro.ClassTripleProj
public import KineticRiesz.Impl.LaneC.LemFieldderA2T2
/-! Distinct indices, before projection. Use the full force in L^(8/5). -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
variable {E : Type*} [MeasurableSpace E] {N : ℕ}
variable {μ ν ρ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
variable {F : E → E → E → ℝ} {p : ℝ}
variable {d : ℕ} {K : E → E → Pos d} {L : E → E → Pos d →L[ℝ] ℝ}

def act (K : E → E → Pos d) (L : E → E → Pos d →L[ℝ] ℝ) (x y z : E) := L x z (K x y)

lemma act_meas (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L)) :
    Measurable (unc (act K L)) := by
  have hK' : Measurable (fun q : E × E × E => K q.1 q.2.1) :=
    hK.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hL' : Measurable (fun q : E × E × E => L q.1 q.2.2) :=
    hL.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact (continuous_fst.clm_apply continuous_snd).measurable.comp (hL'.prodMk hK')

lemma act_center (hk : ∀ᵐ x ∂μ, Integrable (K x) ν ∧ ∫ y, K x y ∂ν = 0)
    (hl : ∀ᵐ x ∂μ, Integrable (L x) ρ ∧ ∫ z, L x z ∂ρ = 0) :
    (∀ᵐ q ∂μ.prod ρ, ∫ y, act K L q.1 y q.2 ∂ν = 0) ∧
    (∀ᵐ q ∂μ.prod ν, ∫ z, act K L q.1 q.2 z ∂ρ = 0) := by
  constructor
  · filter_upwards [(measurePreserving_fst (μ := μ) (ν := ρ)).quasiMeasurePreserving.ae hk] with q hq
    unfold act
    rw [(L q.1 q.2).integral_comp_comm hq.1, hq.2, map_zero]
  · filter_upwards [(measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hl] with q hq
    unfold act
    rw [← ContinuousLinearMap.integral_apply hq.1, hq.2]; rfl

lemma act_lp {A : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hk : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ^ p ∂ν ≤ A) :
    eLpNorm (unc (act K L)) (ENNReal.ofReal p) (μ.prod (ν.prod ρ)) ≤
      A ^ (1 / p) * eLpNorm (Function.uncurry L) 2 (μ.prod ρ) := by
  have hp0 : 0 < p := by linarith
  have hpp : ENNReal.ofReal p ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hp2
  refine le_trans ?_ (mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le
    (μ := μ.prod ρ) (f := Function.uncurry L) hpp) _)
  have hm := act_meas hK hL
  have hp' := (ENNReal.ofReal_pos.2 hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp' ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp' ENNReal.ofReal_ne_top hL.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  rw [lintegral_prod _ (hm.enorm.pow_const p).aemeasurable,
    lintegral_prod _ (hL.enorm.pow_const p).aemeasurable,
    ← lintegral_const_mul _ (hL.enorm.pow_const p).lintegral_prod_right']
  refine lintegral_mono_ae ?_
  filter_upwards [hk] with x hx
  have hKx : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
  have hLx : Measurable (L x) := hL.comp (measurable_const.prodMk measurable_id)
  refine le_trans (b := ∫⁻ q : E × E, ‖K x q.1‖ₑ ^ p * ‖L x q.2‖ₑ ^ p ∂ν.prod ρ) ?_ ?_
  · refine lintegral_mono fun q => ?_
    rw [mul_comm, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact ENNReal.rpow_le_rpow (ContinuousLinearMap.le_opENorm _ _) hp0.le
  · rw [lintegral_prod_mul (hKx.enorm.pow_const p).aemeasurable (hLx.enorm.pow_const p).aemeasurable]
    exact mul_le_mul_left hx _

#print axioms act_lp
end KineticRiesz.Pro.Class.Triple
