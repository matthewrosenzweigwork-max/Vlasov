module

public import KineticRiesz.Impl.LaneC.PropGradientSquarePair

/-!
# prop:gradient G4e/G7f helper (author E, reviewer C): `cmean_pair`

`cmean μ {i, j} F Z = ∫ a, ∫ b, F (update (update Z i a) j b) ∂μ j ∂μ i` for `i ≠ j`, `F` measurable and bounded
(form fixed by B, G7_ANSWERS B-5): B's defining equation `cmean_eq` (PropGradientSquare b196cb63) followed by
`integral_pi_resample_pair` (PropGradientSquarePair).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Function

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [MeasurableSpace E]

/-- **Pair conditional mean** as an iterated integral over the two resampled coordinates. -/
theorem cmean_pair (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] {i j : ι} (hij : i ≠ j)
    {F : (ι → E) → ℝ} {C : ℝ} (hF : Measurable F) (hb : ∀ Z, |F Z| ≤ C) (Z : ι → E) :
    cmean μ {i, j} F Z = ∫ a, ∫ b, F (update (update Z i a) j b) ∂μ j ∂μ i :=
  (cmean_eq μ {i, j} F Z).trans (integral_pi_resample_pair μ hij hF hb Z)

end KineticRiesz.Impl.LaneC.PropGradientAux
