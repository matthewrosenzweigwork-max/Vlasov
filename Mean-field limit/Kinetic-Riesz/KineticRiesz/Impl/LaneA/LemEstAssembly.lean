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
public import KineticRiesz.Impl.LaneA.LemEstAngMom
public import KineticRiesz.Impl.LaneP.LemEst.LE10e
public import KineticRiesz.Impl.LaneP.LemEst.LE10f
public import KineticRiesz.Impl.LaneJ.LemEst.LemEst10a
public import KineticRiesz.Impl.LaneJ.LemEst.LemEst10b
public import KineticRiesz.Impl.LaneJ.LemEst.LemEst10c
public import KineticRiesz.Impl.LaneJ.LemEst.LemEst10d

/-!
# lem:est LE-21 (author A): assembly of `lem_est` at the exact frozen type, from the conjunct providers

`lem_est_of_providers` has the binders and the conclusion of the frozen `KineticRiesz.LaneF.lem_est` (bytes cut by
Workers/A/tools/mk_le21.py), with the providers that are not yet staged as explicit premises (`Le8iStmt`, `Le10gStmt`,
`Le18Stmt`, `Le19Stmt`, `Le20Stmt`; each the provider's own statement bytes, quantified over the frozen binders).
Staged providers are used directly: C1 `LemEstAngMom.lemEst_C1`, LE-10a-d (J), LE-10e and LE-10f (P).
Choice (C-2 of the route review, plan LE-21): `H₀ = max` of the providers' `H₀`; `b₀ = min` of their `b₀` and
`(Tst - T)²` (which discharges the window premise `√(bst/2^k) ≤ Tst - T` of LE-18 and LE-19); then for given `H, bst, φ`:
`C = max 0 (max C₁₈ (max C₁₉ C₂₀))` (every bound is monotone in `C`: the scale powers are `≥ 0` and `1 + log n ≥ 1`) and
`N₀ = max` of all the providers' `N₀`. The D-E1 clauses per species come from `IsCompFlow.regular` (`C²`, bounded support).
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Impl.LaneA.LemEstAssembly
open KineticRiesz KineticRiesz.LaneF
open Classical

/-- LE-8i (A, `LemEstPicExp.lemEst_exists`): C2a existence, `N₀` before `χ`. -/
@[expose] def Le8iStmt : Prop :=
  ∀ (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀),
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∃ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ)

/-- LE-10g (P, `LE10g.le10g`, statement 2a4a1f6c). -/
@[expose] def Le10gStmt : Prop :=
  ∀ (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀),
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
            avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t (z.1, v) z') z.2)

/-- LE-18 (eq:avg, joint and one argument fixed): frozen bytes, with the window premise of LE-19. -/
@[expose] def Le18Stmt : Prop :=
  ∀ (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀),
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        Real.sqrt (bst / 2 ^ k) ≤ Tst - T →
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
              (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s))))

/-- LE-19 (J, `Le19Final.le19_eq_linfty`). -/
@[expose] def Le19Stmt : Prop :=
  ∀ (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀),
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        Real.sqrt (bst / 2 ^ k) ≤ Tst - T →
        (∀ z z' : Phase d, 0 < compDens f₀ Ψ i t z → 0 < compDens f₀ Ψ j t z' →
          |avgU s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z'| ≤
              C * (1 + Real.log (nG N)) ^ C *
                (bst / 2 ^ k) ^ (1 / 2 - (((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)) ∧
            ‖gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t z z'‖ ≤
              C * (1 + Real.log (nG N)) ^ C *
                (bst / 2 ^ k) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s)))

/-- LE-20 (P, eq:same, statement 96ac74a2). -/
@[expose] def Le20Stmt : Prop :=
  ∀ (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀),
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ H₀ b₀ : ℝ, 0 < b₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
    ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i j : Fin (nG N), i ≠ j → ∀ t ∈ Icc (0 : ℝ) T, ∀ k : ℕ,
        ∫⁻ p : Phase d × Phase d,
            ENNReal.ofReal (‖centeredKernel f₀ N (side N) Ψ (angAvgForce s q hq) j t p.1 p.2‖ *
              ‖gradL s hq f₀ h χ H φ N (side N) Ψ (bst / 2 ^ k) i j t p.1 p.2‖)
            ∂((densMeas (compDens f₀ Ψ i t)).prod (densMeas (compDens f₀ Ψ j t))) ≤
          ENNReal.ofReal (C * (bst / 2 ^ k) ^ (1 / 2 - 2 * orbitExcess d q s))

theorem ofReal_mono_C {C C' x : ℝ} (h : C ≤ C') (hx : 0 ≤ x) :
    ENNReal.ofReal (C * x) ≤ ENNReal.ofReal (C' * x) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hx)

theorem log_mono_C {C C' L x : ℝ} (h : C ≤ C') (h0 : 0 ≤ C') (hL : 1 ≤ L) (hx : 0 ≤ x) :
    C * L ^ C * x ≤ C' * L ^ C' * x := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  refine mul_le_mul_of_nonneg_right ?_ hx
  rcases le_or_gt C 0 with hC | hC
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_nonneg hL0.le C))
      (mul_nonneg h0 (Real.rpow_nonneg hL0.le C'))
  · exact mul_le_mul h (Real.rpow_le_rpow_of_exponent_le hL h) (Real.rpow_nonneg hL0.le C) h0

theorem ofReal_log_mono_C {C C' L x : ℝ} (h : C ≤ C') (h0 : 0 ≤ C') (hL : 1 ≤ L) (hx : 0 ≤ x) :
    ENNReal.ofReal (C * L ^ C * x) ≤ ENNReal.ofReal (C' * L ^ C' * x) :=
  ENNReal.ofReal_le_ofReal (log_mono_C h h0 hL hx)

/-- **LE-21 (conditional on the unstaged providers).** `lem_est` at the exact frozen type. -/
theorem lem_est_of_providers (h8 : Le8iStmt) (h10g : Le10gStmt) (h18 : Le18Stmt) (h19 : Le19Stmt)
    (h20 : Le20Stmt) (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
              (bst / 2 ^ k) ^ (1 / 2 + (1 / 4 - orbitExcess d q s)))) := by
  refine ⟨KineticRiesz.Impl.LaneA.LemEst.lemEst_C1 hd hs0 hs hq hbump T hT, ?_⟩
  intro Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  have hd1 : 1 ≤ d := by omega
  have hsd : s + 1 < (d : ℝ) := by linarith
  obtain ⟨N8, h8N⟩ := h8 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump
    T hT Tst hTT hTst ζ hζ
  obtain ⟨N10e, h10eN⟩ := KineticRiesz.Impl.LaneP.LemEst.le10e d q s hd hs0 hs hq hp horb hextra β η lam A A' A''
    R θ nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ
  obtain ⟨Hf, bf, hbf, h10fH⟩ := KineticRiesz.Impl.LaneP.LemEst.le10f d q s hd hs0 hs hq hp horb hextra β η lam A
    A' A'' R θ nG side hgrid hgrid0 f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨Hg, bg, hbg, h10gH⟩ := h10g d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0
    f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨H18, b18, hb18, h18H⟩ := h18 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0
    f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨H19, b19, hb19, h19H⟩ := h19 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0
    f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  obtain ⟨H20, b20, hb20, h20H⟩ := h20 d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0
    f₀ c h hbump T hT Tst hTT hTst ζ hζ χ hχ hχ0 hχ1
  have hw : 0 < (Tst - T) ^ 2 := pow_pos (by linarith) 2
  refine ⟨max Hf (max Hg (max H18 (max H19 H20))), min bf (min bg (min b18 (min b19 (min b20 ((Tst - T) ^ 2))))),
    lt_min hbf (lt_min hbg (lt_min hb18 (lt_min hb19 (lt_min hb20 hw)))), ?_⟩
  intro H hH bst hbst hb φ φfar hφ
  simp only [max_le_iff] at hH
  simp only [le_min_iff] at hb
  obtain ⟨hHf, hHg, hH18, hH19, hH20⟩ := hH
  obtain ⟨hbf', hbg', hb18', hb19', hb20', hbw⟩ := hb
  obtain ⟨Nf, hfN⟩ := h10fH H hHf bst hbst hbf' φ φfar hφ
  obtain ⟨Ng, hgN⟩ := h10gH H hHg bst hbst hbg' φ φfar hφ
  obtain ⟨C18, N18, h18N⟩ := h18H H hH18 bst hbst hb18' φ φfar hφ
  obtain ⟨C19, N19, h19N⟩ := h19H H hH19 bst hbst hb19' φ φfar hφ
  obtain ⟨C20, N20, h20N⟩ := h20H H hH20 bst hbst hb20' φ φfar hφ
  refine ⟨max 0 (max C18 (max C19 C20)), max N8 (max N10e (max Nf (max Ng (max N18 (max N19 N20))))),
    fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN8, hN10e, hNf, hNg, hN18, hN19, hN20⟩ := hN
  have hC0 : (0 : ℝ) ≤ max 0 (max C18 (max C19 C20)) := le_max_left _ _
  have hC18 : C18 ≤ max 0 (max C18 (max C19 C20)) := le_max_of_le_right (le_max_left _ _)
  have hC19 : C19 ≤ max 0 (max C18 (max C19 C20)) :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hC20 : C20 ≤ max 0 (max C18 (max C19 C20)) :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨h8N N hN8, fun Ψ hΨ => ?_⟩
  obtain ⟨B, Rr, hreg⟩ := hΨ.regular
  refine ⟨fun l t' ht' x => ?_, fun x x' hg => KineticRiesz.Impl.LaneJ.LemEst.Tor10d.lemEst_10d s q hq x x' hg,
    fun i j hij t ht k => ?_⟩
  · obtain ⟨hc2, -, hsupp⟩ := hreg l t' ht'
    exact ⟨KineticRiesz.Impl.LaneJ.LemEst.Tor10a.lemEst_10a hd1 s hsd _ hc2.continuous Rr hsupp x,
      fun k => KineticRiesz.Impl.LaneJ.LemEst.Tor10b.lemEst_10b s hs0 q hq bst hbst φ φfar hφ k _ hc2.continuous
        Rr hsupp x,
      fun z hz => KineticRiesz.Impl.LaneJ.LemEst.TenC.lemEst_10c _ hc2 z hz⟩
  · have hk : bst / 2 ^ k ≤ (Tst - T) ^ 2 :=
      (div_le_self hbst.le (one_le_pow₀ one_le_two)).trans hbw
    have hwin : Real.sqrt (bst / 2 ^ k) ≤ Tst - T := by
      have := Real.sqrt_le_sqrt hk
      rwa [Real.sqrt_sq (by linarith)] at this
    have hx : ∀ e : ℝ, 0 ≤ (bst / 2 ^ k) ^ e := fun e => Real.rpow_nonneg (by positivity) e
    have hL : 1 ≤ 1 + Real.log (nG N) := by linarith [Real.log_natCast_nonneg (nG N)]
    obtain ⟨a1, a2, a3, a4⟩ := h18N N hN18 Ψ hΨ i j hij t ht k hwin
    have l19 := h19N N hN19 Ψ hΨ i j hij t ht k hwin
    have s20 := h20N N hN20 Ψ hΨ i j hij t ht k
    refine ⟨fun z z' hz hz' => ⟨hfN N hNf Ψ hΨ i j hij t ht k z z' hz hz', hgN N hNg Ψ hΨ i j hij t ht k z z' hz hz'⟩,
      h10eN N hN10e Ψ hΨ i j hij t ht, a1.trans (ofReal_mono_C hC18 (hx _)), a2.trans (ofReal_mono_C hC18 (hx _)),
      fun z z' hz hz' => ⟨(l19 z z' hz hz').1.trans (log_mono_C hC19 hC0 hL (hx _)),
        (l19 z z' hz hz').2.trans (log_mono_C hC19 hC0 hL (hx _))⟩,
      s20.trans (ofReal_mono_C hC20 (hx _)),
      fun z' hz' => ⟨(a3 z' hz').1.trans (ofReal_log_mono_C hC18 hC0 hL (hx _)),
        (a3 z' hz').2.trans (ofReal_log_mono_C hC18 hC0 hL (hx _))⟩,
      fun z hz => ⟨(a4 z hz).1.trans (ofReal_log_mono_C hC18 hC0 hL (hx _)),
        (a4 z hz).2.trans (ofReal_log_mono_C hC18 hC0 hL (hx _))⟩⟩

end KineticRiesz.Impl.LaneA.LemEstAssembly
