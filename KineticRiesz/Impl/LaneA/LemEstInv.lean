module

public import KineticRiesz.Impl.LaneA.LemEstConj
public import KineticRiesz.Impl.LaneA.LemEstUniq
public import KineticRiesz.Impl.LaneF.EstBasic

/-!
# lem:est LE-9a (I) (author A): rotation invariance of `μ_{i,t}`

"All `μ_{i,t}` are invariant" (l.3983; TC-2 clause (I)). For bump data `f₀` (invariant by eq:bump), a cutoff
`ζ` in `IsCompCutoff` (invariant by definition) and any comparison flow `Ψ` in `IsCompFlow`, the conjugated
flow `O_α⁻¹ Ψ O_α` is again in the class (`LemEstConj.isCompFlow_conj`), so it equals `Ψ` by uniqueness in
the class (`LemEstUniq.compFlow_unique`), and `μ_{i,t} ∘ O_α = μ_{i,t}`.
-/

set_option autoImplicit false

public section

open Set MeasureTheory

namespace KineticRiesz.Impl.LaneA.LemEstInv

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

variable {d : ℕ}

/-- **LE-9a (I).** Rotation invariance of the comparison densities. -/
theorem compDens_rot_invariant (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    {q : ℕ} {hq : 2 * q ≤ d} {c : ℝ} {h f₀ : Phase d → ℝ} (hbump : BumpWith q hq c h f₀)
    {ζ : Pos d → ℝ} {N : ℕ} {side : Fin n → Fin q → ℕ} {Tst : ℝ}
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d} (hζ : IsCompCutoff s q hq f₀ Tst ζ)
    (hΨ : IsCompFlow s q hq f₀ ζ N side Tst Ψ) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ (α : Fin q → ℝ) (y : Phase d),
      compDens f₀ Ψ i t (phaseRotation q hq α y) = compDens f₀ Ψ i t y := by
  intro i t ht α y
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Tst := ⟨le_rfl, ht.1.trans ht.2⟩
  have hf₀ : ∀ α z, f₀ (phaseRotation q hq α z) = f₀ z := bump_invariant hbump
  have hc := LemEstConj.isCompFlow_conj hf₀ hζ.2.1 hΨ α
  have he := LemEstUniq.compFlow_unique hd hs0 hsd hζ hc hΨ i t ht 0 h0
  have := congrFun (LemEstConj.compDens_conj q hq α hf₀ Ψ i t) y
  rw [← this]
  simp only [compDens, he]

end KineticRiesz.Impl.LaneA.LemEstInv
