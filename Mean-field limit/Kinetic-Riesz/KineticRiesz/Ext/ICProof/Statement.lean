module
public import KineticRiesz.Impl.LaneI.X7gIC3Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

set_option autoImplicit false

/-! IC.1 mapping probe (statement elaboration only; proposal, not approved, not frozen). -/

@[expose] public section

namespace KineticRiesz.Crosswalk.IC1Probe

open MeasureTheory KineticRiesz KineticRiesz.Impl.LaneI.X7gIC3

/-- Candidate text for eq:ser (source l.8918-8927) in the consumers' vocabulary. -/
def serreIC1Stmt : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A : ℝ × Pos d → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (M : ℝ),
      (∀ i j, Integrable (fun p => A p i j)) →
      HasCompactSupport A →
      (∀ p, (A p).PosSemidef) →
      (∀ (Ψ : ℝ × Pos d → Fin (d + 1) → ℝ) (K : ℝ),
          (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => Ψ p i)) →
          (∀ i, HasCompactSupport (fun p => Ψ p i)) →
          (∀ p i, |Ψ p i| ≤ K) →
          |rowDivPair A Ψ| ≤ M * K) →
      ∫⁻ p, ENNReal.ofReal ((A p).det ^ ((1 : ℝ) / d)) ≤
        ENNReal.ofReal (C * M ^ (1 + (1 : ℝ) / d))

end KineticRiesz.Crosswalk.IC1Probe
