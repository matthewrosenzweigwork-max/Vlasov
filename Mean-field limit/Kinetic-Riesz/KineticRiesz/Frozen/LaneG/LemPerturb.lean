-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import KineticRiesz.Frozen.LaneG.IsAllowedCenters
public import KineticRiesz.Frozen.LaneG.IsCFSolutionIcc
public import KineticRiesz.Frozen.LaneG.IsMeanZero
public import KineticRiesz.Frozen.LaneG.IsPairOrbit
public import KineticRiesz.Frozen.LaneG.IsPairParamDomain
public import KineticRiesz.Frozen.LaneG.IsTripleOrbit
public import KineticRiesz.Frozen.LaneG.PairParam
public import KineticRiesz.Frozen.LaneG.AccelA
public import KineticRiesz.Frozen.LaneG.GrpConfig
public import KineticRiesz.Frozen.LaneG.LipL
public import KineticRiesz.Frozen.LaneG.StepH
public import KineticRiesz.Frozen.LaneG.TripleRef
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Impl.LaneG.LemPerturb

/-!
# Frozen theorem `KineticRiesz.LaneG.lem_perturb` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.6226-6236)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.LaneG
open MeasureTheory Filter Topology Set

/-- Candidate v1.1 (P-1 hoist, P-3 cap invariance): lem:perturb (l.6226-6236), stated for every compact parameter restriction; pairs for
`d ≥ 2`, triples for `d = 1`. Exact solution in the R-6b form; no pushforward (R-W3 not triggered). -/
theorem lem_perturb (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    -- pairs (d ≥ 2)
    (2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ D H : ℝ,
      ((0 < s → 1 / (d : ℝ) < D ∧ D < H ∧ H < 1 / s) ∧ (s = 0 → D = 3 ∧ H = 1000)) →
      ∀ ρC ρP C₀ R₀ r ρ₄ c : ℝ, 0 < ρC → 0 < ρP → 0 < C₀ → 2 * ρC < R₀ →
      (s = 0 → 0 < ρ₄ ∧ 0 < r ∧ r + ρ₄ < ρC ∧ 0 < c) →
      ∀ K : Set (PairParam d), IsCompact K → (∀ k ∈ K, IsPairParamDomain s k) →
      (∀ N : ℕ, 0 < N → ∀ k ∈ K, ∃ w, IsPairOrbit s lam N k w) ∧
      ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 2 * n →
        (∀ (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d 2),
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 2 n C P →
          (∀ i, ∃ k ∈ K, IsPairOrbit s lam (2 * n) k (w i)) →
          ∃ x : ℝ → Config d (2 * n),
            IsCFSolutionIcc (odeField s lam) (-stepH H (2 * n)) (stepH H (2 * n)) (grpConfig C P w 0) x ∧
            (∀ x', IsCFSolutionIcc (odeField s lam) (-stepH H (2 * n)) (stepH H (2 * n))
                (grpConfig C P w 0) x' → ∀ t ∈ Icc (-stepH H (2 * n)) (stepH H (2 * n)), x' t = x t) ∧
            ∀ t ∈ Icc (-stepH H (2 * n)) (stepH H (2 * n)), ∀ j,
              ‖(x t j).1 - (grpConfig C P w t j).1‖ ≤ Cst * t ^ 2 * accelA d s D (2 * n) ∧
              ‖(x t j).2 - (grpConfig C P w t j).2‖ ≤ Cst * |t| * accelA d s D (2 * n)) ∧
        ∀ (C P C' P' : Fin n → Pos d) (w : Fin n → ℝ → Config d 2),
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 2 n C P →
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 2 n C' P' →
          (∀ i, ∃ k ∈ K, IsPairOrbit s lam (2 * n) k (w i)) →
          ∀ x x' : ℝ → Config d (2 * n),
            IsCFSolutionIcc (odeField s lam) (-stepH H (2 * n)) (stepH H (2 * n)) (grpConfig C P w 0) x →
            IsCFSolutionIcc (odeField s lam) (-stepH H (2 * n)) (stepH H (2 * n)) (grpConfig C' P' w 0) x' →
            ∀ t ∈ Icc (-stepH H (2 * n)) (stepH H (2 * n)), ∀ j,
              max (‖((x t j).1 - (grpConfig C P w t j).1) - ((x' t j).1 - (grpConfig C' P' w t j).1)‖ /
                    stepH H (2 * n))
                  ‖((x t j).2 - (grpConfig C P w t j).2) - ((x' t j).2 - (grpConfig C' P' w t j).2)‖ ≤
                Cst * stepH H (2 * n) ^ 2 * lipL d s D (2 * n) *
                  ⨆ i, max (‖C i - C' i‖ / stepH H (2 * n)) ‖P i - P' i‖) ∧
    -- triples (d = 1, 0 < s < 1)
    -- (P-1) the neighbourhood depends only on s (sec:triple); λ, D, H and the allowed-set
    -- parameters are chosen after it
    (∀ hd : d = 1, ∃ U ∈ 𝓝 (tripleRef (⟨0, by omega⟩ : Fin d)),
      ∀ lam : ℝ, 0 < lam → ∀ D H : ℝ,
      ((0 < s → 1 / (d : ℝ) < D ∧ D < H ∧ H < 1 / s) ∧ (s = 0 → D = 3 ∧ H = 1000)) →
      ∀ ρC ρP C₀ R₀ r ρ₄ c : ℝ, 0 < ρC → 0 < ρP → 0 < C₀ → 2 * ρC < R₀ →
      (s = 0 → 0 < ρ₄ ∧ 0 < r ∧ r + ρ₄ < ρC ∧ 0 < c) →
      ∀ K : Set (Config d 3), IsCompact K → K ⊆ U → (∀ X ∈ K, IsMeanZero X) →
      (∀ N : ℕ, 0 < N → ∀ X ∈ K, ∃ w, IsTripleOrbit s lam N X w) ∧
      ∃ Cst : ℝ, 0 < Cst ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 3 * n →
        (∀ (C P : Fin n → Pos d) (w : Fin n → ℝ → Config d 3),
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 3 n C P →
          (∀ i, ∃ X ∈ K, IsTripleOrbit s lam (3 * n) X (w i)) →
          ∃ x : ℝ → Config d (3 * n),
            IsCFSolutionIcc (odeField s lam) (-stepH H (3 * n)) (stepH H (3 * n)) (grpConfig C P w 0) x ∧
            (∀ x', IsCFSolutionIcc (odeField s lam) (-stepH H (3 * n)) (stepH H (3 * n))
                (grpConfig C P w 0) x' → ∀ t ∈ Icc (-stepH H (3 * n)) (stepH H (3 * n)), x' t = x t) ∧
            ∀ t ∈ Icc (-stepH H (3 * n)) (stepH H (3 * n)), ∀ j,
              ‖(x t j).1 - (grpConfig C P w t j).1‖ ≤ Cst * t ^ 2 * accelA d s D (3 * n) ∧
              ‖(x t j).2 - (grpConfig C P w t j).2‖ ≤ Cst * |t| * accelA d s D (3 * n)) ∧
        ∀ (C P C' P' : Fin n → Pos d) (w : Fin n → ℝ → Config d 3),
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 3 n C P →
          IsAllowedCenters d s D ρC ρP C₀ R₀ r ρ₄ c 3 n C' P' →
          (∀ i, ∃ X ∈ K, IsTripleOrbit s lam (3 * n) X (w i)) →
          ∀ x x' : ℝ → Config d (3 * n),
            IsCFSolutionIcc (odeField s lam) (-stepH H (3 * n)) (stepH H (3 * n)) (grpConfig C P w 0) x →
            IsCFSolutionIcc (odeField s lam) (-stepH H (3 * n)) (stepH H (3 * n)) (grpConfig C' P' w 0) x' →
            ∀ t ∈ Icc (-stepH H (3 * n)) (stepH H (3 * n)), ∀ j,
              max (‖((x t j).1 - (grpConfig C P w t j).1) - ((x' t j).1 - (grpConfig C' P' w t j).1)‖ /
                    stepH H (3 * n))
                  ‖((x t j).2 - (grpConfig C P w t j).2) - ((x' t j).2 - (grpConfig C' P' w t j).2)‖ ≤
                Cst * stepH H (3 * n) ^ 2 * lipL d s D (3 * n) *
                  ⨆ i, max (‖C i - C' i‖ / stepH H (3 * n)) ‖P i - P' i‖) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneG.lem_perturb d s hs
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz.LaneG
-- FROZEN_ANCHOR_SUFFIX_END
