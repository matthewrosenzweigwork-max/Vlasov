module

public import KineticRiesz.Impl.LaneJ.LemEst.Le19Main
public import KineticRiesz.Impl.LaneT.LemEst.ScoreDer

/-!
# LE-19 unconditional discharge `le19_eq_linfty` (lane J, helper H1 for lem:est, author lane A), source l.4200-4201

Statement of record: `Workers/J/notes/LE19_STATEMENT.lean.txt` v2 (sha256 f6fd9677...), the `eq:linfty` conjunct of the frozen `lem_est`
with the window premise `√(bst/2^k) ≤ Tst - T` (see `Le19Main`). This file only discharges the single premise
`hscore : Le17bScoreStmtE` of `Le19Main.le19_of_17bScore` by T's staged LE-17b-score theorem `compFlow_score_bounds`
(`KineticRiesz.Impl.LaneT.LemEst.ScoreDer`), whose statement is, byte for byte, the body of `Le17bScoreStmtE`
(`CondPropsE`, sha 888f01a6). No hypothesis beyond the frozen `lem_est` binders remains.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneJ.LemEst.Le19Final

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneT.LemEst

open Classical in
theorem le19_eq_linfty (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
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
                (bst / 2 ^ k) ^ (-(((d - q : ℕ) : ℝ) / 2 + orbitExcess d q s))) :=
  Le19Main.le19_of_17bScore d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0
    f₀ c h hbump T hT
    (compFlow_score_bounds d q s hd hs0 hs hq hp horb hextra β η lam A A' A'' R θ nG side hgrid hgrid0
      f₀ c h hbump T hT)

end KineticRiesz.Impl.LaneJ.LemEst.Le19Final
