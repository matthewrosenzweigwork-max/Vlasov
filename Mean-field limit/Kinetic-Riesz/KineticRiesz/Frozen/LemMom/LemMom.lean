-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import KineticRiesz.Frozen.LemMom.IsCentered
public import KineticRiesz.Frozen.LemMom.UstatNonident
public import KineticRiesz.Frozen.LemMom.KernelB
public import KineticRiesz.Frozen.LemMom.KernelM
public import KineticRiesz.Frozen.LemMom.KernelL
public import KineticRiesz.Impl.LemMom

/-!
# Frozen theorem `KineticRiesz.lem_mom` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.701-711)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KineticRiesz

/-- lem:mom (l.701-711): eq:nonident, eq:tailgrid and the restricted exponential moment. -/
theorem lem_mom :
    ∃ C : ℝ, 0 < C ∧
    (∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (ℙ : Measure Ω)
      [IsProbabilityMeasure ℙ] (n : ℕ) (Z : Fin n → Ω → E) (μ : Fin n → Measure E)
      (b : Fin n → Fin n → E → E → ℝ),
      (∀ i, Measurable (Z i)) → iIndepFun Z ℙ → (∀ i, ℙ.map (Z i) = μ i) →
      (∀ i k, i < k → IsCentered (μ i) (μ k) (b i k)) →
      ∀ j : ℕ, Even j → 2 ≤ j →
        eLpNorm (ustatNonident b Z) j ℙ ≤
          ENNReal.ofReal (C * j) *
            (kernelB μ b ^ 2 + 2 * j * kernelL μ b ^ 2 / n + (j : ℝ≥0∞) ^ 2 * kernelM μ b ^ 2 / n ^ 2)
              ^ (1 / 2 : ℝ)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ B₀ : ℝ, 0 < B₀ → ∀ C_L c₀ : ℝ, 0 < c₀ → ∃ n₀ : ℕ, ∃ K₀ : ℝ,
      ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (ℙ : Measure Ω)
        [IsProbabilityMeasure ℙ] (n : ℕ) (Z : Fin n → Ω → E) (μ : Fin n → Measure E)
        (b : Fin n → Fin n → E → E → ℝ),
        n₀ ≤ n →
        (∀ i, Measurable (Z i)) → iIndepFun Z ℙ → (∀ i, ℙ.map (Z i) = μ i) →
        (∀ i k, i < k → IsCentered (μ i) (μ k) (b i k)) →
        kernelB μ b ≤ ENNReal.ofReal B₀ →
        kernelL μ b ≤ ENNReal.ofReal (C_L * (1 + Real.log n) ^ C_L) →
        kernelM μ b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 - c₀)) →
        (∀ u : ℝ, 1 ≤ u → u ≤ Real.log n ^ 2 →
          ℙ {ω | u < |ustatNonident b Z ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * u / B₀))) ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (c / (2 * B₀) * |ustatNonident b Z ω|)) *
            {ω | |ustatNonident b Z ω| ≤ Real.log n ^ 2}.indicator 1 ω ∂ℙ ≤ ENNReal.ofReal K₀ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.lem_mom
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz
-- FROZEN_ANCHOR_SUFFIX_END
