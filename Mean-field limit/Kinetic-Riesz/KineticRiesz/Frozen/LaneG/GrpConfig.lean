module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.LaneG.grpConfig` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.6205-6206)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG
open MeasureTheory Filter Topology Set

/-- Member `a` of group `i` at time `t` of the isolated motions: `x̂ = C_i + tP_i + y_{i,a}(t)`,
`v̂ = P_i + y'_{i,a}(t)` (l.6205-6206). At `t = 0`: the central configuration. -/
@[expose] def grpConfig {d m n : ℕ} (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d m) (t : ℝ) :
    Config d (m * n) :=
  fun j => (C (finProdFinEquiv.symm j).2 + t • P (finProdFinEquiv.symm j).2 +
      (w (finProdFinEquiv.symm j).2 t (finProdFinEquiv.symm j).1).1,
    P (finProdFinEquiv.symm j).2 + (w (finProdFinEquiv.symm j).2 t (finProdFinEquiv.symm j).1).2)

end KineticRiesz.LaneG
