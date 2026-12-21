module

public import KineticRiesz.Pro.ClassPairMoment
public import KineticRiesz.Pro.ClassFamilies
public import KineticRiesz.Pro.ClassOrder

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneB.LemStats

variable {n : ℕ} {E : Type*} [MeasurableSpace E]

def pairEval (B : Fin n → Fin n → E → E → ℝ) (p : Fin n × Fin n) (x : Fin n → E) : ℝ :=
  B p.1 p.2 (x p.1) (x p.2)

theorem pairEval_meas {B : Fin n → Fin n → E → E → ℝ} {p : Fin n × Fin n}
    (hB : Measurable (Function.uncurry (B p.1 p.2))) :
    Measurable (pairEval B p) :=
  hB.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2) :
    Measurable (fun x : Fin n → E => (x p.1,x p.2)))

variable (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

theorem disjoint_pair_cov {B : Fin n → Fin n → E → E → ℝ} {p q : Fin n × Fin n}
    (hp : p.1 ≠ p.2) (h₁ : q.1 ≠ p.1) (h₂ : q.2 ≠ p.1)
    (h₃ : q.1 ≠ p.2) (h₄ : q.2 ≠ p.2)
    (hB : Measurable (Function.uncurry (B p.1 p.2)))
    {C : ℝ} (hC : ∀ x y, |B p.1 p.2 x y| ≤ C)
    (hZ : ∫ x, pairEval B p x ∂Measure.pi μ = 0)
    (hI : Integrable (fun x => pairEval B p x * pairEval B q x) (Measure.pi μ)) :
    ∫ x, pairEval B p x * pairEval B q x ∂Measure.pi μ = 0 := by
  let A := fun x => pairEval B p x * pairEval B q x
  have hi := (measurePreserving_update μ p.1).integrable_comp_of_integrable hI
  have hi' : Integrable (fun x => ∫ u, A (Function.update x p.1 u) ∂μ p.1) (Measure.pi μ) :=
    hi.integral_prod_left
  have hmp := Triple.mp_pair μ hp
  have hprod : Integrable (Function.uncurry (B p.1 p.2)) ((μ p.1).prod (μ p.2)) :=
    Integrable.of_bound hB.aestronglyMeasurable C (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hC _ _)
  have he := integral_map (μ := Measure.pi μ) hmp.measurable.aemeasurable
    (f := Function.uncurry (B p.1 p.2)) (by rw [hmp.map_eq]; exact hB.aestronglyMeasurable)
  rw [hmp.map_eq, integral_prod_symm _ hprod] at he
  have he' : ∫ y, ∫ z, B p.1 p.2 z y ∂μ p.1 ∂μ p.2 = 0 := he.trans hZ
  rw [integral_eq_integral_update μ p.1 hI]
  change ∫ x, ∫ u, A (Function.update x p.1 u) ∂μ p.1 ∂Measure.pi μ = 0
  rw [integral_eq_integral_update μ p.2 hi']
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  simp only [A,pairEval,Function.update_self,Function.update_of_ne hp.symm,
    Function.update_of_ne h₁,Function.update_of_ne h₂,
    Function.update_of_ne h₃,Function.update_of_ne h₄,integral_mul_const,he',zero_mul,
    Pi.zero_apply]

end KineticRiesz.Pro.Class
