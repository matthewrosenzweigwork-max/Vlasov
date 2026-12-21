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
public import KineticRiesz.Impl.LaneB.LemStatsD2

/-!
# Provider for `KineticRiesz.lem_stats` (lem:stats, l.772-788), lane B

The statement below is the frozen statement of `KineticRiesz.lem_stats`
(staging/KineticRiesz/Frozen/LaneB/LemStats.lean, anchor laneb.lem_stats_v1), copied byte for byte
between `theorem` and `:=`. Clauses: (a) `lem_stats_a` (LemStatsA), (b) `lem_stats_b` (LemStatsB),
(c) `lem_stats_c` (LemStatsC), (d) `lem_stats_d` (LemStatsD1/D2).
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Impl.LaneB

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
  ⟨fun N μ _ b hb => LemStats.lem_stats_a N μ b hb, LemStats.lem_stats_b, LemStats.lem_stats_c,
    LemStats.lem_stats_d⟩

end KineticRiesz.Impl.LaneB
