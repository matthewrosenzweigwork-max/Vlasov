module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Frozen definition `KineticRiesz.kernelL` (lem:mom setup, Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.694-700)

FROZEN (coordinator-approved, Coordination/frozen-anchors.json). Do not edit.
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KineticRiesz

/-- `L` = max over `i<k` of the row and column `L²` norms (l.697-698), in `ℝ≥0∞`. -/
@[expose] noncomputable def kernelL {E : Type*} [MeasurableSpace E] {n : ℕ} (μ : Fin n → Measure E)
    (b : Fin n → Fin n → E → E → ℝ) : ℝ≥0∞ :=
  ⨆ i, ⨆ k, ⨆ (_ : i < k),
    max (essSup (fun z => eLpNorm (b i k z) 2 (μ k)) (μ i))
        (essSup (fun z' => eLpNorm (fun z => b i k z z') 2 (μ i)) (μ k))

end KineticRiesz
