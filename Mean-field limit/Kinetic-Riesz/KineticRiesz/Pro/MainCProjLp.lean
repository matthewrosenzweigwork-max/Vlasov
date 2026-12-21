module
public import KineticRiesz.Pro.MainCH
public import KineticRiesz.Impl.LaneB.LemStatsD1

/-! Lᵖ contractivity of integration in one label on product
probability spaces and the cost of subtracting a contraction. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneB.LemStats
variable {N : ℕ}

theorem eLpNorm_average {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) {G : E × F → ℝ} (hm : Measurable G) :
    eLpNorm (fun y => ∫ x, G (x,y) ∂μ) (ENNReal.ofReal p) ν ≤
      eLpNorm G (ENNReal.ofReal p) (μ.prod ν) := by
  have hp0 : 0 < p := by linarith
  have h1 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h1 ENNReal.ofReal_ne_top
    hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h1 ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le,lintegral_prod_symm _ (hm.enorm.pow_const p).aemeasurable]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun y => ?_) (by positivity)
  exact (ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) hp0.le).trans
    (lintegral_rpow_jensen μ (fun x => G (x,y))
      (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable p hp)

theorem eLpNorm_sub_average {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) {G : E × F → ℝ} (hm : Measurable G) :
    eLpNorm (fun q => G q - ∫ x, G (x,q.2) ∂μ) (ENNReal.ofReal p) (μ.prod ν) ≤
      2 * eLpNorm G (ENNReal.ofReal p) (μ.prod ν) := by
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  let J := fun y => ∫ x, G (x,y) ∂μ
  have hJ : Measurable J := hm.stronglyMeasurable.integral_prod_left'.measurable
  change eLpNorm (G - J ∘ Prod.snd) _ _ ≤ _
  refine (eLpNorm_sub_le h1).trans ?_
  rw [two_mul,eLpNorm_comp_measurePreserving hJ.aestronglyMeasurable measurePreserving_snd]
  exact add_le_add le_rfl (eLpNorm_average hp hm)

#print axioms eLpNorm_sub_average
end KineticRiesz.Pro.MainC
