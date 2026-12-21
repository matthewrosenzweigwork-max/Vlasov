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
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.LaneG.srcS` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.5774-5775)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG
open MeasureTheory Filter Topology Set

/-- Source instance (l.5774-5775): interchange of `e_1, e_d` if `d ≥ 2`, and `-1` on the line. -/
@[expose] def srcS (d : ℕ) : Pos d ≃ₗᵢ[ℝ] Pos d :=
  if h : 2 ≤ d then
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (⟨0, by omega⟩ : Fin d) ⟨d - 1, by omega⟩)
  else LinearIsometryEquiv.neg ℝ

end KineticRiesz.LaneG
