-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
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
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.LaneF.BumpWith
public import KineticRiesz.Frozen.LaneF.ExtraCond
public import KineticRiesz.Frozen.LaneF.IsCompCutoff
public import KineticRiesz.Frozen.LaneF.IsCompFlow
public import KineticRiesz.Frozen.LaneF.IsDyadicPartition
public import KineticRiesz.Frozen.LaneF.IsGridFamily
public import KineticRiesz.Frozen.LaneF.PowersCond
public import KineticRiesz.Frozen.LaneF.AngAvgForce
public import KineticRiesz.Frozen.LaneF.AvgU
public import KineticRiesz.Frozen.LaneF.AvgV
public import KineticRiesz.Frozen.LaneF.CenteredKernel
public import KineticRiesz.Frozen.LaneF.CompDens
public import KineticRiesz.Frozen.LaneF.DyadicPiece
public import KineticRiesz.Frozen.LaneF.GradL
public import KineticRiesz.Frozen.LaneF.GridDist
public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.LaneF.TransKernel
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.planeRotation
public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.Shared.rieszTMax
public import KineticRiesz.Impl.LaneF.LemEst

/-!
# Frozen theorem `KineticRiesz.LaneF.lem_est` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.4109-4121)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF
open Classical in

/-- Lemma 4.3 (lem:est, l.4109-4121). Here `e = orbitExcess`, `p = d - q`, `a = p/2 + e`, `κ = 1/4 - e` (eq:a,
l.3797), and `C_n = C(1 + log n)^C`. Norms are in `L²(μ_{i,t} ⊗ μ_{j,t})` (l.4056); `‖·‖_∞` is taken over the
positivity sets ("uniformly on the reference supports"). The pairs are `i ≠ j`, `t ∈ [0,T]`, and the dyadic
scales are `b = b_*/2^k`. -/
theorem lem_est (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    (∃ Tst : ℝ, T < Tst ∧ ENNReal.ofReal Tst < rieszTMax s f₀ ∧
      ∃ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ) ∧
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∃ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ) ∧
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      -- D-E1 (v2.2, R-4): the Bochner integrals and derivatives inside the defs are genuine
      (∀ l : Fin (nG N), ∀ t' ∈ Icc (0 : ℝ) Tst, ∀ x : Pos d,
        Integrable (fun y : Phase d => rieszForce s (x - y.1)) (densMeas (compDens f₀ Ψ l t')) ∧
        (∀ k : ℕ, Integrable (fun y : Phase d => dyadicPiece s q hq φ (bst / 2 ^ k) x y.1)
          (densMeas (compDens f₀ Ψ l t'))) ∧
        ∀ z : Phase d, 0 < compDens f₀ Ψ l t' z →
          DifferentiableAt ℝ (fun v : Pos d => Real.log (compDens f₀ Ψ l t' (z.1, v))) z.2) ∧
      (∀ x x' : Pos d, 0 < gridDist q hq x x' →
        IntegrableOn (fun α : Fin q → ℝ => rieszForce s (x - planeRotation q hq α x'))
          (Set.pi univ (fun _ : Fin q => Icc (0 : ℝ) (2 * Real.pi)))) ∧
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        -- D-E1 (v2.2, R-4), at this pair, time and scale
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          IntervalIntegrable (fun u => transKernel s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t u z z')
            volume 0 (Real.sqrt (bst / 2 ^ k)) ∧
          DifferentiableAt ℝ (fun v : Pos d =>
            avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t (z.1, v) z') z.2) ∧
        (∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
          Integrable (fun y : Phase d => angAvgForce s q hq z.1 y.1) (densMeas (compDens f₀ Ψ j t))) ∧
        -- eq:avg
        eLpNorm (fun p : Phase d × Phase d =>
            avgV s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) +
          eLpNorm (fun p : Phase d × Phase d =>
            gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
        eLpNorm (fun p : Phase d × Phase d =>
            avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2) 2
            ((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s))) ∧
        -- eq:linfty
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          |avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z'| ≤
            C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 - (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) ∧
          ‖gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z'‖ ≤
            C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))) ∧
        -- eq:same
        ∫⁻ p : Phase d × Phase d,
            ENNReal.ofReal (‖centeredKernel f₀ N (side N) Ψ (angAvgForce s q hq) j t p.1 p.2‖ *
              ‖gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2‖)
            ∂((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 2 - 2 * orbitExcess d q s)) ∧
        -- eq:avg with one argument fixed, at cost C_n
        (∀ z' : Phase d, 0 < compDens f₀ Ψ j t z' →
          eLpNorm (fun z => avgV s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) +
            eLpNorm (fun z => gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) ≤
            ENNReal.ofReal (C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
          eLpNorm (fun z => avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ i t)) ≤
            ENNReal.ofReal (C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s)))) ∧
        (∀ z : Phase d, 0 < compDens f₀ Ψ i t z →
          eLpNorm (fun z' => avgV s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) +
            eLpNorm (fun z' => gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) ≤
            ENNReal.ofReal (C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 4 - orbitExcess d q s)) ∧
          eLpNorm (fun z' => avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z') 2
              (densMeas (compDens f₀ Ψ j t)) ≤
            ENNReal.ofReal (C * (1 + Real.log (nG N)) ^ C *
              (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s)))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneF.lem_est d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz.LaneF
-- FROZEN_ANCHOR_SUFFIX_END
