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
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.vlasovForce

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Two-time flow `Z_{u,t}` (`u, t ∈ [0,T]`, phase at time `u` of the characteristic through `z` at
time `t`) of the field `(v, K * ρ_{f_r}(x))`, for a solution `f` given on `[0,T]` (L902, L1277). -/
@[expose] def IsVlasovTwoTimeFlowOn {d : ℕ} (K : Pos d → Pos d) (T : ℝ≥0)
    (f : Icc (0 : ℝ) T → Phase d → ℝ) (Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) :
    Prop :=
  ∀ t : Icc (0 : ℝ) T, ∀ z : Phase d, Z t t z = z ∧
    ∀ u : Icc (0 : ℝ) T, HasDerivWithinAt (fun r : ℝ => Z (projIcc 0 (T : ℝ) T.2 r) t z)
      ((Z u t z).2, vlasovForce K (f u) (Z u t z).1) (Icc 0 (T : ℝ)) u

end KineticRiesz
