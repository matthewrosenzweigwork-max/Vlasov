import Mathlib
import TerminalFieldCoulomb.Frozen.SpatialDensity
import TerminalFieldCoulomb.Frozen.CoulombField
import TerminalFieldCoulomb.Frozen.PhasePoint

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- `f` is a `C¹` solution on `[0,∞) × ℝ⁶` of `∂ₜf + v·∇ₓf + c (K*ρ)·∇ᵥf = 0`, `f(0) = f₀`,
with absolutely convergent density and field integrals. `c = 1` is the manuscript's
normalization (`E = K*ρ`); `c = 1/(4π)` is Glassey's eq. (4.1) with `γ = +1`.
Conjuncts, in order: `C¹` on `[0,∞) × ℝ⁶`; initial datum; density integrable; field
integrable; the equation. -/
def IsC1VlasovPoissonSolution (c : ℝ) (f₀ : Phase → ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (Ici 0 ×ˢ univ) ∧
  f 0 = f₀ ∧
  (∀ t, 0 ≤ t → ∀ x, Integrable fun v => f t (phase x v)) ∧
  (∀ t, 0 ≤ t → ∀ x, Integrable fun y => spatialDensity f t y • coulombForce (x - y)) ∧
  (∀ t, 0 ≤ t → ∀ x v,
    fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) (Ici 0 ×ˢ univ) (t, phase x v)
      (1, phase v (c • coulombField f t x)) = 0)

end TerminalFieldCoulomb
