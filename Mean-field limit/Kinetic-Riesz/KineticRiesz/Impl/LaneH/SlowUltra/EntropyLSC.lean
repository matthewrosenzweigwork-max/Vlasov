module

public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyWeak
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Filter Topology Set InformationTheory
open scoped ENNReal BoundedContinuousFunction

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]

noncomputable def expBounded (f : α →ᵇ ℝ) : α →ᵇ ℝ :=
  ⟨⟨fun x => Real.exp (f x), Real.continuous_exp.comp f.continuous⟩,
    ⟨2 * Real.exp ‖f‖,fun x y => by
      change dist (Real.exp (f x)) (Real.exp (f y)) ≤ _
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [Real.exp_le_exp.2 (f.apply_le_norm x),
        Real.exp_le_exp.2 (f.apply_le_norm y),Real.exp_pos (f x),Real.exp_pos (f y)]⟩⟩

omit [OpensMeasurableSpace α] in
theorem tendsto_entropyScore (μ ν : Measure α) (μn νn : ℕ → Measure α)
    (hμ : ∀ g : α →ᵇ ℝ, Tendsto (fun n => ∫ x, g x ∂(μn n)) atTop (𝓝 (∫ x, g x ∂μ)))
    (hν : ∀ g : α →ᵇ ℝ, Tendsto (fun n => ∫ x, g x ∂(νn n)) atTop (𝓝 (∫ x, g x ∂ν)))
    (g : α →ᵇ ℝ) :
    Tendsto (fun n => entropyScore (μn n) (νn n) g) atTop (𝓝 (entropyScore μ ν g)) := by
  have hh := ((hμ g).add_const 1).sub (hν (expBounded g))
  exact hh

/-- Joint weak lower semicontinuity of relative entropy, with no fixed
reference law and no density bound. Serves the mutual-information term. -/
theorem klDiv_le_liminf (μ ν : Measure α) (μn νn : ℕ → Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [∀ n, IsProbabilityMeasure (μn n)] [∀ n, IsProbabilityMeasure (νn n)]
    [(μ + ν).WeaklyRegular] [NormalSpace α] [BorelSpace α]
    (hμ : ∀ g : α →ᵇ ℝ, Tendsto (fun n => ∫ x, g x ∂(μn n)) atTop (𝓝 (∫ x, g x ∂μ)))
    (hν : ∀ g : α →ᵇ ℝ, Tendsto (fun n => ∫ x, g x ∂(νn n)) atTop (𝓝 (∫ x, g x ∂ν))) :
    klDiv μ ν ≤ liminf (fun n => klDiv (μn n) (νn n)) atTop := by
  rw [klDiv_eq_iSup_boundedContinuous]
  refine iSup_le fun g => ?_
  have h := (ENNReal.tendsto_ofReal (tendsto_entropyScore μ ν μn νn hμ hν g)).liminf_eq
  rw [← h]
  exact liminf_le_liminf (Eventually.of_forall fun n => score_le_klDiv (μ := μn n) (ν := νn n)
    (boundedContinuous_test g))

end KineticRiesz.Impl.LaneH.SlowUltra
