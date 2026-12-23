module
public import KineticRiesz.Ext.KRFluct.Paths

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open FourierTransform BesselPotentialSpace
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d N : ℕ} {q : ℝ} {T : ℝ≥0}

def plane (ξ : PhaseE d) (x : Phase d) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * inner ℝ ξ (toE d x)) * Complex.I)

def coef (ρ : Phase d → ℝ) (ξ : PhaseE d) (Z : Config d N) : ℂ :=
  ((Real.sqrt N)⁻¹ : ℂ) * ∑ i, (plane ξ (Z i) - ∫ y, plane ξ y ∂densMeas ρ)

end KineticRiesz.Pro.Fluct
