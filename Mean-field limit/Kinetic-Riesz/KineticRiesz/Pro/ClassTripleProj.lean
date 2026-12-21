module
public import KineticRiesz.Pro.ClassTriple
public import KineticRiesz.Frozen.LemMom.IsCentered
/-! Projection in the first coordinate of a nonidentically distributed triple. -/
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

def project (μ : Measure E) (F : E → E → E → ℝ) (y z : E) : ℝ :=
  ∫ x, F x y z ∂μ
def rest (μ : Measure E) (F : E → E → E → ℝ) (x y z : E) : ℝ := F x y z - project μ F y z
def unc (F : E → E → E → ℝ) (a : E × E × E) := F a.1 a.2.1 a.2.2

lemma project_meas (μ : Measure E) [IsProbabilityMeasure μ] (hm : Measurable (unc F)) :
    Measurable (Function.uncurry (project μ F)) :=
  (hm.stronglyMeasurable.integral_prod_left').measurable

lemma project_centered (hi : Integrable (unc F) (μ.prod (ν.prod ρ)))
    (h2 : ∀ᵐ q ∂μ.prod ρ, ∫ y, F q.1 y q.2 ∂ν = 0)
    (h3 : ∀ᵐ q ∂μ.prod ν, ∫ z, F q.1 q.2 z ∂ρ = 0) :
    IsCentered ν ρ (project μ F) := by
  have hp : Integrable (fun a : (E × E) × E => F a.1.1 a.1.2 a.2) ((μ.prod ν).prod ρ) :=
    (measurePreserving_prodAssoc μ ν ρ).integrable_comp_of_integrable hi
  have hp' : Integrable (fun a : (E × E) × E => F a.1.1 a.2 a.1.2) ((μ.prod ρ).prod ν) :=
    (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ρ) (ν := ν))).comp
      (measurePreserving_prodAssoc μ ρ ν)).integrable_comp_of_integrable hi
  refine ⟨hi.integral_prod_right,?_,?_⟩
  · filter_upwards [hp'.prod_left_ae, Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h3)] with y hy hc
    change ∫ z, (∫ x, F x y z ∂μ) ∂ρ = 0
    rw [← integral_integral_swap hy]
    exact integral_eq_zero_of_ae hc
  · filter_upwards [hp.prod_left_ae, Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h2)] with z hz hc
    change ∫ y, (∫ x, F x y z ∂μ) ∂ν = 0
    rw [← integral_integral_swap hz]
    exact integral_eq_zero_of_ae hc

lemma project_lp (hm : Measurable (unc F)) (hp : 1 ≤ p) :
    eLpNorm (Function.uncurry (project μ F)) (ENNReal.ofReal p) (ν.prod ρ) ≤
      eLpNorm (unc F) (ENNReal.ofReal p) (μ.prod (ν.prod ρ)) := by
  have hp0 : 0 < p := by linarith
  have hp' := (ENNReal.ofReal_pos.2 hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp' ENNReal.ofReal_ne_top
        (project_meas μ hm).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp' ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le,
      lintegral_prod_symm _ (hm.enorm.pow_const p).aemeasurable]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  refine lintegral_mono fun yz => ?_
  have h : Measurable (fun x => F x yz.1 yz.2) := hm.comp (measurable_id.prodMk measurable_const)
  exact (ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) hp0.le).trans
    (lintegral_rpow_jensen μ _ h.aestronglyMeasurable p hp)

#print axioms project_centered
#print axioms project_lp
end KineticRiesz.Pro.Class.Triple
