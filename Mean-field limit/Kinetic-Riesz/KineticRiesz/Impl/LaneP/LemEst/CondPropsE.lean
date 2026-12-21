module

public import KineticRiesz.Impl.LaneA.LemEstTC2
public import KineticRiesz.Impl.LaneF.TimeAvg

/-!
# lem:est (lane P, helper S3): the T-lane premises of the conditional helpers `le10g_of_17b` and `le20_of_17b` (exposed defs)

Three `Prop` definitions whose bodies are byte-identical to the statement texts of T's nodes
LE-17b-flow (`Workers/T/notes/LE17bflow_STATEMENT.lean.txt`, sha256 cd766a18...), LE-17b-score (888f01a6...) and
LE-14c-vel (9da82d69...); binder prefix and quantifier prefix are lem:est's. Not a provider of any closure.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

namespace KineticRiesz.Impl.LaneP.LemEst

open Classical in
/-- Verbatim statement of record of T's node (statement text sha256 prefix cd766a18, `T/notes/LE17bflow_STATEMENT.lean.txt`): the `example` of that text with `example` replaced by `def Le17bFlowStmtE`.
Only used as a premise of conditional helpers; the unconditional closures take T's theorem. -/
def Le17bFlowStmtE (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) : Prop :=
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∃ Cx Cv : ℝ, 0 ≤ Cx ∧ 0 ≤ Cv ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i : Fin (nG N), ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u : ℝ, 0 ≤ u → t + u ≤ Tst →
      ∀ z : Phase d, ∃ DY : Pos d →L[ℝ] Phase d,
        HasFDerivAt (fun v => Ψ i t (t + u) (z.1, v)) DY z.2 ∧
        (∀ y : Pos d, ‖(DY y).1‖ ≤ Cx * u * ‖y‖) ∧ (∀ y : Pos d, ‖DY y‖ ≤ Cv * ‖y‖)

open Classical in
/-- Verbatim statement of record of T's node (statement text sha256 prefix 888f01a6, `T/notes/LE17bscore_STATEMENT.lean.txt`): the `example` of that text with `example` replaced by `def Le17bScoreStmtE`.
Only used as a premise of conditional helpers; the unconditional closures take T's theorem. -/
def Le17bScoreStmtE (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) : Prop :=
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ r : ℝ, r ≤ 1 / 2 → χ r = 0) →
      (∀ r : ℝ, 1 ≤ r → χ r = 1) →
    ∃ cχ cG : ℝ, 0 ≤ cχ ∧ 0 ≤ cG ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i : Fin (nG N), ∀ τ ∈ Icc (0 : ℝ) Tst, ∀ H : ℝ, 0 ≤ H → ∀ w : Phase d, 0 < compDens f₀ Ψ i τ w →
        -- value of the cut score
        (|χ (H * Real.log (nG N) * h (Ψ i τ 0 w))| *
            ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (w.1, v))) w.2‖ ≤
              cχ * ((h (Ψ i τ 0 w))⁻¹) ^ 2 ∧
         |χ (H * Real.log (nG N) * h (Ψ i τ 0 w))| *
            ‖fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (w.1, v))) w.2‖ ≤
              cχ * (2 * (H * Real.log (nG N))) ^ 2) ∧
        -- derivative of the cut-off score field
        ∃ DA : Phase d →L[ℝ] (Pos d →L[ℝ] ℝ),
          HasFDerivAt (fun y : Phase d => χ (H * Real.log (nG N) * h (Ψ i τ 0 y)) •
            (if 0 < compDens f₀ Ψ i τ y then
              fderiv ℝ (fun v => Real.log (compDens f₀ Ψ i τ (y.1, v))) y.2
             else (0 : Pos d →L[ℝ] ℝ))) DA w ∧
          ‖DA‖ ≤ cG * (((h (Ψ i τ 0 w))⁻¹) ^ 2 + ((h (Ψ i τ 0 w))⁻¹) ^ 3) ∧
          ‖DA‖ ≤ cG * ((2 * (H * Real.log (nG N))) ^ 2 + (2 * (H * Real.log (nG N))) ^ 3)

open Classical in
/-- Verbatim statement of record of T's node (statement text sha256 prefix 9da82d69, `T/notes/LE14cvel_STATEMENT.lean.txt`): the `example` of that text with `example` replaced by `def Le14cVelStmtE`.
Only used as a premise of conditional helpers; the unconditional closures take T's theorem. -/
def Le14cVelStmtE (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s))
    (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ)
    (hgrid : 0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      ∃ m, IsGridFamily q β η lam nG m side)
    (hgrid0 : q = 0 → ∀ N, nG N = N)
    (f₀ : Phase d → ℝ) (c : ℝ) (h : Phase d → ℝ) (hbump : BumpWith q hq c h f₀)
    (T : ℝ) (hT : ENNReal.ofReal T < rieszTMax s f₀) : Prop :=
    ∀ Tst : ℝ, T < Tst → ENNReal.ofReal Tst < rieszTMax s f₀ →
    ∀ ζ : Pos d → ℝ, IsCompCutoff s q hq f₀ Tst ζ →
    ∀ δ Rb Rp : ℝ, 0 < δ → 0 ≤ Rb → 0 ≤ Rp →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ Ψ : Fin (nG N) → ℝ → ℝ → Phase d → Phase d, IsCompFlow s q hq f₀ ζ N (side N) Tst Ψ →
      ∀ i : Fin (nG N), ∀ t ∈ Icc (0 : ℝ) Tst, ∀ r : ℝ, 0 < r → r ≤ r₀ → t + r ≤ Tst →
      ∀ b : ℝ, 0 < b → b ≤ 1 / 2 →
      ∀ x : Pos d, (∀ l, δ ≤ planeRadius q hq l x) →
      ∀ p : Pos d, (∀ l, planeRadius q hq l p ≤ Rp) →
        volume {v : Pos d | v ∈ Metric.closedBall (0 : Pos d) Rb ∧
            gridDist q hq (Ψ i t (t + r) (x, v)).1 p ≤ 2 * b} ≤
          ENNReal.ofReal (C * kerMin (((d - q : ℕ) : ℝ)) (r / b))

end KineticRiesz.Impl.LaneP.LemEst
