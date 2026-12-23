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
public import KineticRiesz.Frozen.LaneC.Sec2.KRPair
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.vlasovForce

/-!
# Frozen definition `KineticRiesz.LaneC.Sec2.IsPairPath` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.1278-1285)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}

/-- The pair of characteristics on `[u₀,t]` with prescribed endpoint at `t` (l.1278-1285):
accelerations `F_u(x_i) + K^{[R]}(x_i - x_j)/(N-1)`, `{i,j} = {1,2}`. For `d ≥ 3`, `K^{[R]} = 0` and
these are the Vlasov characteristics `Z_{u,t}(z_i)`. -/
@[expose] def IsPairPath (K : Pos d → Pos d) (χ : Pos d → ℝ) (f : ℝ → Phase d → ℝ) (N : ℕ)
    (R u₀ t : ℝ) (P : Phase d × Phase d → ℝ → Phase d × Phase d) : Prop :=
  ∀ zz : Phase d × Phase d, P zz t = zz ∧ ∀ u ∈ Icc u₀ t,
    HasDerivWithinAt (P zz)
      (((P zz u).1.2, vlasovForce K (f u) (P zz u).1.1 +
          ((N : ℝ) - 1)⁻¹ • KR K χ R ((P zz u).1.1 - (P zz u).2.1)),
       ((P zz u).2.2, vlasovForce K (f u) (P zz u).2.1 +
          ((N : ℝ) - 1)⁻¹ • KR K χ R ((P zz u).2.1 - (P zz u).1.1)))
      (Icc u₀ t) u

end KineticRiesz.LaneC.Sec2
