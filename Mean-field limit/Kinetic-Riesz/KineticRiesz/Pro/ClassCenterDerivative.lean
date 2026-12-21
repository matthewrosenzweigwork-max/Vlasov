module

public import KineticRiesz.Pro.EstAvgMeas

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}


theorem integral_fderiv_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → Pos d → ℝ) {v₀ : Pos d} {S : Set (Pos d)} (hS : S ∈ 𝓝 v₀)
    (hm : ∀ v, Measurable (fun y => f y v))
    (hz : ∀ v ∈ S, Integrable (fun y => f y v) μ ∧ ∫ y, f y v ∂μ = 0)
    {C : ℝ} (hd : ∀ᵐ y ∂μ, ∀ v ∈ S, DifferentiableAt ℝ (f y) v ∧ ‖fderiv ℝ (f y) v‖ ≤ C) :
    Integrable (fun y => fderiv ℝ (f y) v₀) μ ∧ ∫ y, fderiv ℝ (f y) v₀ ∂μ = 0 := by
  have h := mem_of_mem_nhds hS
  have hmeas := KineticRiesz.Pro.Est.aesm_velocity μ f (fun _ => v₀)
    (fun r => (hm _).aestronglyMeasurable) (hd.mono fun y hy => (hy _ h).1)
  have hi := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun v y => f y v) (F' := fun v y => fderiv ℝ (f y) v)
    (x₀ := v₀) (bound := fun _ => C) (s := S) hS
    (Eventually.of_forall fun v => (hm v).aestronglyMeasurable) (hz _ h).1 hmeas
    (hd.mono fun _ hy v hv => (hy _ hv).2) (integrable_const C)
    (hd.mono fun _ hy v hv => (hy _ hv).1.hasFDerivAt)
  have h0 : HasFDerivAt (fun v => ∫ y, f y v ∂μ) (0 : Pos d →L[ℝ] ℝ) v₀ := by
    refine (hasFDerivAt_const (0 : ℝ) v₀).congr_of_eventuallyEq ?_
    exact eventually_of_mem hS (fun v hv => (hz v hv).2)
  exact ⟨Integrable.of_bound hmeas C (hd.mono fun _ hy => (hy _ h).2), hi.unique h0⟩

end KineticRiesz.Pro.Class
