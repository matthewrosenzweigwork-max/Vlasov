module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.phaseRotation
public import KineticRiesz.Frozen.Shared.velocitySlab

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Hypotheses on `f₀` of Sec. 1.4 (L342-351) for exponent `s` and `q` planes: probability density,
finite second velocity moment, an invariant lower semicontinuous representative `f̃`, and eq:slabs
for it (suprema and Lipschitz seminorms in `ℝ≥0∞`, so no junk). -/
@[expose] def IsRotationAdmissible {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) :
    Prop :=
  IsProbDensity f₀ ∧ Integrable (fun z : Phase d => ‖z.2‖ ^ 2 * f₀ z) ∧
  ∃ g : Phase d → ℝ, LowerSemicontinuous g ∧ g =ᵐ[volume] f₀ ∧
    (∀ α z, g (phaseRotation q hq α z) = g z) ∧
    (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (g z)) < ⊤ ∧
    ((d : ℝ) - 2 < s → (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ⨆ z' ∈ velocitySlab ν,
      ⨆ (_ : z ≠ z'), edist (g z) (g z') / edist z z') < ⊤)

end KineticRiesz
