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
public import KineticRiesz.Frozen.LaneG.SepB
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.LaneG.IsAllowedCenters` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.6159-6181)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG
open MeasureTheory Filter Topology Set

/-- The allowed set for centers and boosts (l.6159-6181): concentric closed balls, all center
distances `> 8B`, eq:count for `s > 0`, the four-ball condition for `s = 0`. -/
@[expose] def IsAllowedCenters (d : ℕ) (s D ρC ρP C₀ R₀ r ρ₄ c : ℝ) (m n : ℕ)
    (C P : Fin n → Pos d) : Prop :=
  (∀ i, ‖C i‖ ≤ ρC ∧ ‖P i‖ ≤ ρP) ∧
    (∀ i l, i ≠ l → 8 * sepB D (m * n) < ‖C i - C l‖) ∧
    (0 < s → ∀ i, ∀ R ∈ Icc (sepB D (m * n)) R₀,
      ((Finset.univ.filter fun l => l ≠ i ∧ ‖C l - C i‖ ≤ R).card : ℝ) ≤
        C₀ * (((m * n : ℕ) : ℝ) * R ^ d + Real.log (m * n : ℕ))) ∧
    (s = 0 → ∀ j : Fin d, (j.val = 0 ∨ j.val = d - 1) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      c * n ≤ ((Finset.univ.filter fun i => ‖C i - (σ * r) • EuclideanSpace.single j (1 : ℝ)‖ ≤ ρ₄).card : ℝ))

end KineticRiesz.LaneG
