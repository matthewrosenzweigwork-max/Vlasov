module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Frozen definition `KineticRiesz.ustatNonident` (lem:mom setup, Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.694-700)

FROZEN (coordinator-approved, Coordination/frozen-anchors.json). Do not edit.
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KineticRiesz

/-- `𝒰(b) = n⁻¹ ∑_{i<k} b_{ik}(Z_i, Z_k)` (l.696). -/
@[expose] noncomputable def ustatNonident {Ω E : Type*} {n : ℕ} (b : Fin n → Fin n → E → E → ℝ)
    (Z : Fin n → Ω → E) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    b p.1 p.2 (Z p.1 ω) (Z p.2 ω)

end KineticRiesz
