module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Frozen definition `KineticRiesz.kernelB` (lem:mom setup, Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.694-700)

FROZEN (coordinator-approved, Coordination/frozen-anchors.json). Do not edit.
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KineticRiesz

/-- `B = max_{i<k} ‖b_{ik}‖_2` (l.696), in `ℝ≥0∞`. -/
@[expose] noncomputable def kernelB {E : Type*} [MeasurableSpace E] {n : ℕ} (μ : Fin n → Measure E)
    (b : Fin n → Fin n → E → E → ℝ) : ℝ≥0∞ :=
  ⨆ i, ⨆ k, ⨆ (_ : i < k), eLpNorm (Function.uncurry (b i k)) 2 ((μ i).prod (μ k))

end KineticRiesz
