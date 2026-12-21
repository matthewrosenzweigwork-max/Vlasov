-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.LemMom.IsCentered
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.ustat
public import KineticRiesz.Impl.LaneB.LemStats

/-!
# Frozen theorem `KineticRiesz.lem_stats` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.772-788)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- lem:stats (l.772-788), stated for an arbitrary probability law `μ` on `𝔻` (R-B2: ruled
strengthening of the `f_t` setup of l.758-765; consumers instantiate `μ := densMeas (f t)`).
Clause (a) `‖𝒰(b)‖₂ ≤ 2‖b‖₂`; (b) eq:moment with `C_j` depending only on `j` (RULED scope);
(c) eq:tail with an absolute `C > 0` (RULED scope; `0 ≤ L` is TYPING, R-B3); (d) eq:triple with an
absolute `C > 0` uniform in `p ∈ [1,2]` (S3 literal). `d₂(b)` (l.766-769), the normalized sum over
ordered distinct triples, and "centered in each of three variables" are written out in place. -/
theorem lem_stats {d : ℕ} :
    (∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ] (b : Phase d → Phase d → ℝ),
      IsCentered μ μ b →
      eLpNorm (ustat (N := N) b) 2 (Measure.pi fun _ : Fin N => μ) ≤
        2 * eLpNorm (Function.uncurry b) 2 (μ.prod μ)) ∧
    (∀ j : ℕ, Even j → 2 ≤ j → ∃ C_j : ℝ, ∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (b : Phase d → Phase d → ℝ), IsCentered μ μ b →
      eLpNorm (ustat (N := N) b) j (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal C_j * (eLpNorm (Function.uncurry b) 2 (μ.prod μ) +
          ENNReal.ofReal ((N : ℝ) ^ (-(1 / 2 : ℝ))) *
            max (essSup (fun z => eLpNorm (b z) 2 μ) μ)
              (essSup (fun z => eLpNorm (fun z' => b z' z) 2 μ) μ) +
          ENNReal.ofReal ((N : ℝ)⁻¹) * eLpNorm (Function.uncurry b) ∞ (μ.prod μ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (bN : ℕ → Phase d → Phase d → ℝ) (b : Phase d → Phase d → ℝ) (L q : ℝ),
      (∀ N, IsCentered μ μ (bN N)) →
      AEStronglyMeasurable (Function.uncurry b) (μ.prod μ) →
      Tendsto (fun N => eLpNorm (Function.uncurry (bN N) - Function.uncurry b) 2 (μ.prod μ))
        atTop (𝓝 0) →
      0 ≤ L → eLpNorm (Function.uncurry b) 2 (μ.prod μ) ≤ ENNReal.ofReal L → 1 ≤ q →
      limsup (fun N => ∫⁻ Z, ENNReal.ofReal (|ustat (N := N) (bN N) Z| - C * L * q)
          ∂(Measure.pi fun _ : Fin N => μ)) atTop ≤ ENNReal.ofReal (C * L * Real.exp (-q))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
      (G : Phase d → Phase d → Phase d → ℝ) (p : ℝ),
      (Integrable (fun r : Phase d × Phase d × Phase d => G r.1 r.2.1 r.2.2) (μ.prod (μ.prod μ)) ∧
        (∀ᵐ q ∂(μ.prod μ), ∫ z, G z q.1 q.2 ∂μ = 0) ∧
        (∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 z q.2 ∂μ = 0) ∧
        ∀ᵐ q ∂(μ.prod μ), ∫ z, G q.1 q.2 z ∂μ = 0) →
      1 ≤ p → p ≤ 2 →
      eLpNorm (fun Z : Config d N => (((N : ℝ) - 1) ^ 2)⁻¹ *
          ∑ r ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
            (fun r => r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2), G (Z r.1) (Z r.2.1) (Z r.2.2))
          (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (3 / p - 2)) *
          eLpNorm (fun r : Phase d × Phase d × Phase d => G r.1 r.2.1 r.2.2) (ENNReal.ofReal p)
            (μ.prod (μ.prod μ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneB.lem_stats
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz
-- FROZEN_ANCHOR_SUFFIX_END
