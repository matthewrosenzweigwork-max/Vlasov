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
public import KineticRiesz.Impl.LaneP.LemEst.LE10gCondE
public import KineticRiesz.Impl.LaneT.LemEst.FlowDer
public import KineticRiesz.Impl.LaneT.LemEst.ScoreDer

/-!
# lem:est node LE-10g, unconditional closure `le10g` (lane P, helper S3 for lane A), source l.4109-4121

Statement of record: `Workers/P/notes/LE10g_STATEMENT.lean.txt` (sha256 2a4a1f6c...): `v ↦ avgU ... (z.1, v) z'` is differentiable at
`z.2` at positivity points. Discharge of the conditional helper `le10g_of_17b` (LE10gCondE) by T's staged theorems
`compFlow_vel_bounds` (LE-17b-flow, cd766a18) and `compFlow_score_bounds` (LE-17b-score, 888f01a6), whose statements are the
premise defs `Le17bFlowStmtE`, `Le17bScoreStmtE` verbatim. No premises beyond the frozen binders.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

open Classical in
theorem le10g (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) :
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          DifferentiableAt ℝ (fun v : Pos d =>
            avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t (z.1, v) z') z.2) := by
  exact le10g_of_17b d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT
    (KineticRiesz.Impl.LaneT.LemEst.compFlow_vel_bounds d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
      hgrid hgrid0 f₀ c h hbump T hT)
    (KineticRiesz.Impl.LaneT.LemEst.compFlow_score_bounds d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side
      hgrid hgrid0 f₀ c h hbump T hT)

end KineticRiesz.Impl.LaneP.LemEst
