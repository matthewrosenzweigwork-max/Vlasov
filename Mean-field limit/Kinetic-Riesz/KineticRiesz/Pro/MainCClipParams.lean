module
public import KineticRiesz.Impl.LaneC.PropGradientTAsmParams

/-! The same q and m₀ for the displacements, their derivatives, and the deletion
estimates at each retained scale. The formulas are those of the manuscript,
lines 1837–1844. The third range only uses m₀. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open KineticRiesz.Exponents
namespace KineticRiesz.Pro.MainC

def shiftQ (d : ℕ) (xs c₀ c₁ c : ℝ) : ℝ :=
  if d = 3 then interp c₀ c₁ 0.441 0.178 c
  else if d = 4 then interp c₀ c₁ 0.24 0.05265 c
  else interp c₀ c₁ (1 / 4 + xs / 3) (0.6 * xs) c

def shiftM (d : ℕ) (_xs c₀ c₁ c : ℝ) : ℝ :=
  if c ≤ c₁ then
    if d = 3 then interp c₀ c₁ 0.742 0.598 c
    else if d = 4 then interp c₀ c₁ 0.489 0.3754 c
    else interp c₀ c₁ (1 / 3) (1 / 4) c
  else if d = 3 then 0.598 else 0.3754

variable {d : ℕ} {e₂ xs ε e a c₀ c₁ c₂ c : ℝ}

theorem shift_params (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    (h0 : c₀ < c) (h2 : c ≤ c₂) :
    3 ≤ d ∧ d ≤ 5 ∧
    IsParamsRow d xs c₀ c₁ c (shiftQ d xs c₀ c₁ c) (shiftM d xs c₀ c₁ c) := by
  rcases hrow with ⟨_,_,_,_,h1,h2'⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_,_,_,h1',h2'⟩ |
    ⟨_,_,_,_,h1,h2'⟩
  · linarith
  · refine ⟨by decide,by decide,?_⟩
    rcases le_or_gt c c₁ with hc | hc
    · exact Or.inl ⟨h0.le,hc,Or.inl ⟨rfl,rfl,by simp [shiftM,hc]⟩⟩
    · exact Or.inr ⟨hc,Or.inl ⟨rfl,by simp [shiftM,not_le.mpr hc]⟩⟩
  · refine ⟨by decide,by decide,?_⟩
    rcases le_or_gt c c₁ with hc | hc
    · exact Or.inl ⟨h0.le,hc,Or.inr (Or.inl ⟨rfl,rfl,by simp [shiftM,hc]⟩)⟩
    · exact Or.inr ⟨hc,Or.inr ⟨rfl,by simp [shiftM,not_le.mpr hc]⟩⟩
  · have hc : c ≤ c₁ := h2.trans_eq (h2'.trans h1'.symm)
    exact ⟨by decide,by decide,Or.inl ⟨h0.le,hc,Or.inr (Or.inr ⟨rfl,rfl,by simp [shiftM,hc]⟩)⟩⟩
  · linarith

theorem shift_params_radius (hrow : IsTableRow d e₂ xs ε e a c₀ c₁ c₂)
    {N r : ℝ} (hN : 1 < N) (h2 : N^(-c₂) ≤ r) (h0 : r < N^(-c₀)) :
    let c := -Real.log r / Real.log N
    3 ≤ d ∧ d ≤ 5 ∧
    IsParamsRow d xs c₀ c₁ c (shiftQ d xs c₀ c₁ c) (shiftM d xs c₀ c₁ c) := by
  obtain ⟨hlo,hhi⟩ := KineticRiesz.Impl.LaneC.PropGradientAux.logdiv_third hN h2 h0
  exact shift_params hrow hlo hhi

#print axioms shift_params_radius
end KineticRiesz.Pro.MainC
