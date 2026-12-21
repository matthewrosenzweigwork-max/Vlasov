module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Frozen definition `KineticRiesz.IsCentered` (lem:mom setup, Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.694-700)

FROZEN (coordinator-approved, Coordination/frozen-anchors.json). Do not edit.
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KineticRiesz

/-- `b` is centered in each variable for independent variables of laws `μ`, `ν`: its conditional
expectation given either variable vanishes (l.694-695). Integrability is part of the meaning. -/
@[expose] def IsCentered {E : Type*} [MeasurableSpace E] (μ ν : Measure E) (b : E → E → ℝ) :
    Prop :=
  Integrable (Function.uncurry b) (μ.prod ν) ∧ (∀ᵐ z ∂μ, ∫ z', b z z' ∂ν = 0) ∧
    ∀ᵐ z' ∂ν, ∫ z, b z z' ∂μ = 0

end KineticRiesz
