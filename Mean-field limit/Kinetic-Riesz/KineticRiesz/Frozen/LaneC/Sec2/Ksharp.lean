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
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import KineticRiesz.Exponents.Defs
public import KineticRiesz.Frozen.LaneC.Sec2.Kfar
public import KineticRiesz.Frozen.LaneC.Sec2.Kr
public import KineticRiesz.Frozen.LaneC.Sec2.DeltaL
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.LaneC.Sec2.Ksharp` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.1849-1850)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
open Classical in

/-- `K^♮(z,z') = K_far(x-x') + Σ_{L ≥ M} K_L(x-x')(1 - χ((v-v')/δ_L))`, dyadic `L ≤ r₀`
(eq:trunc, l.1849-1850; "The sum uses our dyadic pieces"). The sum has finitely many nonzero terms. -/
@[expose] noncomputable def Ksharp (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M N δ H α : ℝ)
    (z z' : Phase d) : Pos d :=
  Kfar K χ r₀ (z.1 - z'.1) +
    ∑' m : ℕ, if M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀ then
      (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (z.2 - z'.2))) •
        Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) else 0

end KineticRiesz.LaneC.Sec2
