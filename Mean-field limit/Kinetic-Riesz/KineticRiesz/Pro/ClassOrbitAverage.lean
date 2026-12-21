module

public import KineticRiesz.Pro.ClassOrbit

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}


def orbitAverage (τ : ℝ) (G : ℝ × Phase d × Phase d → ℝ) (z y : Phase d) : ℝ :=
  ∫ u in Ioc 0 τ, G (u,z,y)

theorem orbitAverage_meas {G : ℝ × Phase d × Phase d → ℝ} (hG : Measurable G) (τ : ℝ) :
    Measurable (Function.uncurry (orbitAverage τ G)) :=
  (hG.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 τ))).measurable

theorem orbitAverage_int {G : ℝ × Phase d × Phase d → ℝ} (hG : Measurable G)
    {τ C : ℝ} {μ : Measure (Phase d × Phase d)} [IsFiniteMeasure μ]
    (hC : ∀ᵐ x ∂μ, ∀ u ∈ Ioc 0 τ, ‖G (u,x)‖ ≤ C) :
    Integrable (Function.uncurry (orbitAverage τ G)) μ := by
  have hi : Integrable G ((volume.restrict (Ioc 0 τ)).prod μ) := by
    refine Integrable.of_bound hG.aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hC,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with x hx hy
    exact hx _ hy
  exact hi.integral_prod_right

theorem orbitAverage_zero {G : ℝ × Phase d × Phase d → ℝ} (hG : Measurable G)
    {τ C : ℝ} {μ : Measure (Phase d)} [IsFiniteMeasure μ] (z : Phase d)
    (hC : ∀ᵐ y ∂μ, ∀ u ∈ Ioc 0 τ, ‖G (u,z,y)‖ ≤ C)
    (h0 : ∀ u ∈ Ioc 0 τ, ∫ y, G (u,z,y) ∂μ = 0) :
    Integrable (orbitAverage τ G z) μ ∧ ∫ y, orbitAverage τ G z y ∂μ = 0 := by
  let g : Phase d → ℝ → ℝ := fun y u => G (u,z,y)
  have hm : Measurable (Function.uncurry g) :=
    hG.comp (by fun_prop : Measurable (fun p : Phase d × ℝ => (p.2,z,p.1)))
  have hi : Integrable (Function.uncurry g) (μ.prod (volume.restrict (Ioc 0 τ))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hC,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with x hx hy
    exact hx _ hy
  refine ⟨hi.integral_prod_left, ?_⟩
  exact (integral_integral_swap (f := g) hi).trans (integral_eq_zero_of_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc h0))

end KineticRiesz.Pro.Class
