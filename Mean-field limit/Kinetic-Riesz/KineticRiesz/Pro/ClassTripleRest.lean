module
public import KineticRiesz.Pro.ClassTripleProj
/-! Centering the first coordinate of the triple and estimating the remainder. -/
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

lemma centered_rest (hi : Integrable (unc F) (μ.prod (ν.prod ρ)))
    (h2 : ∀ᵐ q ∂μ.prod ρ, ∫ y, F q.1 y q.2 ∂ν = 0)
    (h3 : ∀ᵐ q ∂μ.prod ν, ∫ z, F q.1 q.2 z ∂ρ = 0) :
    Integrable (unc (rest μ F)) (μ.prod (ν.prod ρ)) ∧
    (∀ᵐ q ∂ν.prod ρ, ∫ x, rest μ F x q.1 q.2 ∂μ = 0) ∧
    (∀ᵐ q ∂μ.prod ρ, ∫ y, rest μ F q.1 y q.2 ∂ν = 0) ∧
    (∀ᵐ q ∂μ.prod ν, ∫ z, rest μ F q.1 q.2 z ∂ρ = 0) := by
  have hp := project_centered hi h2 h3
  obtain ⟨h1,hj,hk⟩ := sections μ ν ρ F hi
  refine ⟨hi.sub (measurePreserving_snd.integrable_comp_of_integrable hp.1),?_,?_,?_⟩
  · filter_upwards [h1] with q hq
    unfold rest
    rw [integral_sub hq (integrable_const _), integral_const,probReal_univ,one_smul]
    exact sub_self _
  · filter_upwards [hj,h2,(measurePreserving_snd (μ := μ) (ν := ρ)).quasiMeasurePreserving.ae
      (hp.1.prod_left_ae.and hp.2.2)] with q hq hc hh
    unfold rest
    simp only [Function.uncurry_apply_pair] at hh
    rw [integral_sub hq hh.1, hc, hh.2, sub_zero]
  · filter_upwards [hk,h3,(measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae
      (hp.1.prod_right_ae.and hp.2.1)] with q hq hc hh
    unfold rest
    simp only [Function.uncurry_apply_pair] at hh
    rw [integral_sub hq hh.1, hc, hh.2, sub_zero]

lemma rest_lp (hm : Measurable (unc F)) (hp : 1 ≤ p) :
    eLpNorm (unc (rest μ F)) (ENNReal.ofReal p) (μ.prod (ν.prod ρ)) ≤
      2 * eLpNorm (unc F) (ENNReal.ofReal p) (μ.prod (ν.prod ρ)) := by
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  change eLpNorm (unc F - (Function.uncurry (project μ F)) ∘ Prod.snd) _ _ ≤ _
  refine (eLpNorm_sub_le h1).trans ?_
  rw [eLpNorm_comp_measurePreserving (project_meas μ hm).aestronglyMeasurable
    (measurePreserving_snd (μ := μ) (ν := ν.prod ρ)), two_mul]
  exact add_le_add le_rfl (project_lp hm hp)

#print axioms centered_rest
#print axioms rest_lp
end KineticRiesz.Pro.Class.Triple
