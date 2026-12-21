module

public import KineticRiesz.Frozen.LaneF.CompField
public import KineticRiesz.Impl.LaneF.FieldUnif
public import KineticRiesz.Impl.Holtsmark.FlowTwoSidedC2

/-!
# lem:est LE-8h premises (author A): the helper statements 8g and 8e-t as `Prop`s

Byte copies of the interface statements, used as premises of the conditional 8h-2 (`…_of_helpers`) until the helper
proofs are staged:
- `le8g_contract`: Workers/A/shared/LE8g_contract.lean.txt (AH proves it);
- `le8e_t`: Workers/AH/shared/LE8e_t.lean.txt, sha256 a9611c7770d2a45ec336ecaa7da53a23fd9fb926342223e511336e4588cef2ca.
These are definitions only (no proofs, no axioms). The unconditional 8h-2 instantiates them with AH's staged theorems.
-/

set_option autoImplicit false

public section

open Set MeasureTheory
open scoped NNReal

namespace KineticRiesz.Impl.LaneA.LemEstPicPrem

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.Holtsmark

@[expose] def le8g_contract : Prop :=
  ∀ (d n : ℕ) (s : ℝ), 1 ≤ d → 0 ≤ s → s + 1 < d →
  ∀ (f₀ : Phase d → ℝ) (ω : Fin n → ℝ) (G G' : Fin n → ℝ → Pos d → Pos d)
    (Y Y' : Fin n → ℝ → ℝ → Phase d → Phase d) (T : ℝ) (L Λ : ℝ≥0) (Af R a b : ℝ),
    0 ≤ a → 0 < b → Measurable f₀ → (∀ z, |f₀ z| ≤ Af) → LipschitzWith Λ f₀ →
    -- flow clauses of Y for G (as in LE-8c)
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, Y i t t = id) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ∀ w ∈ Icc (0 : ℝ) T, Y i u w ∘ Y i t u = Y i t w) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, Continuous (Y i t u)) →
    (∀ i z, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u' => Y i t u' z) ((Y i t u z).2, G i u (Y i t u z).1) (Icc 0 T) u) →
    -- flow clauses of Y' for G'
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, Y' i t t = id) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, ∀ w ∈ Icc (0 : ℝ) T, Y' i u w ∘ Y' i t u = Y' i t w) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, Continuous (Y' i t u)) →
    (∀ i z, ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u' => Y' i t u' z) ((Y' i t u z).2, G' i u (Y' i t u z).1) (Icc 0 T) u) →
    -- Lipschitz field, exponential field gap, common support radius of the densities
    (∀ i, ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith L (G i u)) →
    (∀ i, ∀ u ∈ Icc (0 : ℝ) T, ∀ x, ‖G i u x - G' i u x‖ ≤ a * Real.exp (b * u)) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (Y i t 0 y) ≠ 0 → ‖y‖ ≤ R) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (Y' i t 0 y) ≠ 0 → ‖y‖ ≤ R) →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      ‖compField s f₀ ω Y t x - compField s f₀ ω Y' t x‖ ≤
        (∑ j, |ω j|) * ((Λ * fieldConst d s R) * (Real.exp ((1 + L) * T) * (a * Real.exp (b * t) / b)))

@[expose] def le8e_t : Prop :=
  ∀ (d n : ℕ) (s : ℝ), 1 ≤ d → 0 ≤ s → s + 1 < d →
  ∀ (f₀ : Phase d → ℝ) (ω : Fin n → ℝ) (Y : Fin n → ℝ → ℝ → Phase d → Phase d) (T R : ℝ),
    0 ≤ T → ContDiff ℝ 2 f₀ → (∀ z, 0 ≤ f₀ z) →
    (∀ i, ∃ (H : ℝ → Phase d → Phase d) (D : ℝ → Phase d → Phase d →L[ℝ] Phase d)
      (D2 : ℝ → Phase d → Phase d →L[ℝ] (Phase d →L[ℝ] Phase d)) (L L2 : ℝ),
      IsC1FieldM H D L ∧ IsC2DerivM D D2 L2 ∧ IsFlowOf H T (Y i)) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ y, f₀ (Y i t 0 y) ≠ 0 → ‖y‖ ≤ R) →
    (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (compField s f₀ ω Y t)) ∧
    ∀ j ≤ 2, ContinuousOn (fun p : ℝ × Pos d => iteratedFDeriv ℝ j (compField s f₀ ω Y p.1) p.2)
      (Icc 0 T ×ˢ univ)

end KineticRiesz.Impl.LaneA.LemEstPicPrem
