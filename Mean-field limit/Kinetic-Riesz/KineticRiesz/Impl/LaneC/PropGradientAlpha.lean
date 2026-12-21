module

public import KineticRiesz.Exponents.Defs
public import KineticRiesz.Frozen.Shared.EqRange

/-!
# prop:gradient leaf: `1 + s ≤ α` from the frozen premises (seal check for the shifts hypothesis `hαs`)

"We can increase the exponent in eq:K. We always work with `α = d/2 + e = 1 + s` after this increase"
(l.1137). From `prop_gradient`'s own premises `hd35`, `hrange : EqRange d s`, the table row and, for `d = 5`,
the premise `s ≤ (d-1)/2 - xs`: `d = 3` (`s ≤ 0.902`, `α = 1.902`), `d = 4` (`s ≤ 1.455`, `α = 2.455`),
`d = 5` (`α = 3 - xs`).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open KineticRiesz KineticRiesz.Exponents

theorem one_add_s_le_alpha (d : ℕ) (hd35 : 3 ≤ d ∧ d ≤ 5) (s : ℝ) (hrange : EqRange d s)
    {e₂ xs ε e a c₀ c₁ c₂ : ℝ} (row : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (h5 : 5 ≤ d → s ≤ ((d : ℝ) - 1) / 2 - xs) : 1 + s ≤ alpha d e := by
  rcases row with ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨hd6, -⟩
  · omega
  · rcases hrange with ⟨h, -⟩ | ⟨-, hs⟩ | ⟨h, -⟩ | ⟨h, -⟩
    all_goals first | omega | (simp only [alpha]; norm_num; linarith)
  · rcases hrange with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hs⟩ | ⟨h, -⟩
    all_goals first | omega | (simp only [alpha]; norm_num; linarith)
  · have := h5 le_rfl
    simp only [alpha]; norm_num at this ⊢; linarith
  · omega

end KineticRiesz.Impl.LaneC.PropGradientAux
