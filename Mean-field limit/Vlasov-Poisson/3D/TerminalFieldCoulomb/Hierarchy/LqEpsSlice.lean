import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqIntegrated

/-!
# The slice form of the `L^q` energy-identity integrand (`hier_smooth_regularity`, the corresponding source passage)

Named bulk and boundary integrands of `integral_decomp`, parametrised by the four scalar functions
`p₁ = Θ'`, `p₂ = Θ''`, `p_Φ = Φ_Θ`, `p_G = G_Θ` so that the same expression serves the `ε`-regularised
test function `Θ_ε` and its limit `r ↦ r^q`.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Slice

variable {k : ℕ}

/-- The **bulk integrand** `χ · (…)` of the decomposition (dissipation, `φ`-transport, flux/source
terms), with `Θ' = p₁`, `Θ'' = p₂`, evaluated at `F = e^φ H`. -/
noncomputable def lqBulk (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ) (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ) (p₁ p₂ : ℝ → ℝ)
    (Z : Fin k → Phase1) : ℝ :=
  χ Z * (-ν * p₂ (expWt φ H Z) *
          ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2 +
        ν * expWt φ H Z * p₁ (expWt φ H Z) * ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2 +
        p₁ (expWt φ H Z) * expWt φ H Z * fderiv ℝ φ Z (rf Z) +
        Real.exp (φ Z) * p₁ (expWt φ H Z) * fderiv ℝ φ Z (∑ i, vIn i (J Z i + C Z i)) +
        Real.exp (φ Z) * p₂ (expWt φ H Z) *
          fderiv ℝ (expWt φ H) Z (∑ i, vIn i (J Z i + C Z i)) +
        Real.exp (φ Z) * p₁ (expWt φ H Z) * B Z)

/-- The diffusion boundary coefficient `Dχ(e_{ic}) Dφ(e_{ic}) + χ D²φ(e_{ic}, e_{ic})`. -/
noncomputable def lqDiffC (φ χ : (Fin k → Phase1) → ℝ) (i : Fin k) (c : Fin 3)
    (Z : Fin k → Phase1) : ℝ :=
  fderiv ℝ χ Z (velBasis i c) * fderiv ℝ φ Z (velBasis i c) +
    χ Z * fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c)

/-- The **boundary terms** (all carrying `Dχ`, or integrated by parts onto `Dχ`): the diffusion
term with `Φ_Θ = p_Φ`, the transport term with `G_Θ = p_G`, and the cut-off term
`e^φ Θ'(F) Dχ(A)` with `Θ' = p₁`. -/
noncomputable def lqBdry (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (p₁ pΦ pG : ℝ → ℝ) : ℝ :=
  (-ν * ∑ i, ∑ c, ∫ Z, lqDiffC φ χ i c Z * pΦ (expWt φ H Z)) -
    (∫ Z, pG (expWt φ H Z) * fderiv ℝ χ Z (rf Z)) +
    ∫ Z, Real.exp (φ Z) * p₁ (expWt φ H Z) *
      fderiv ℝ χ Z (fluxA ν H (rf Z) Z (J Z) (C Z))

/-- The slice functional: bulk integral plus boundary terms. -/
noncomputable def lqEllAt (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ) (p₁ p₂ pΦ pG : ℝ → ℝ) : ℝ :=
  (∫ Z, lqBulk ν φ H χ rf J C B p₁ p₂ Z) + lqBdry ν φ H χ rf J C p₁ pΦ pG

/-- **Slice identity** (instantiation of `integral_decomp`): the `ℓ`-integrand of the test function
`ψ = e^φ Θ'(e^φ H) χ` is `lqEllAt` with `p₁ = Θ'`, `p₂ = Θ''`, `p_Φ = Φ_Θ`, `p_G = G_Θ`. -/
theorem integral_eq_lqEllAt {ψ' : Space → ℝ} {ζ a : ℝ} {N : ℕ} {E : ℝ → Space → Space} {s : ℝ}
    {φ H χ : (Fin k → Phase1) → ℝ} {Θ : ℝ → ℝ}
    (hΘ : ContDiff ℝ 2 Θ) (hφ : ContDiff ℝ 2 φ) (hH : ContDiff ℝ 1 H) (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (ν : ℝ)
    (hrf : Continuous (retField ψ' ζ a N E s : (Fin k → Phase1) → Fin k → Phase1))
    {J C : (Fin k → Phase1) → Fin k → Space} {B : (Fin k → Phase1) → ℝ}
    (hJ : ∀ i, Measurable fun Z => J Z i) (hC : ∀ i, Measurable fun Z => C Z i)
    (hB : Measurable B) {M : (Fin k → Phase1) → ℝ} (hM : Continuous M)
    (hbd : ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖J Z i‖ ≤ M Z ∧ ‖C Z i‖ ≤ M Z) ∧ |B Z| ≤ M Z) :
    ∫ Z, (fderiv ℝ (psiTest φ H χ Θ) Z
        (fluxA ν H (retField ψ' ζ a N E s Z) Z (J Z) (C Z)) + psiTest φ H χ Θ Z * B Z) =
      lqEllAt ν φ H χ (retField ψ' ζ a N E s) J C B (deriv Θ) (deriv (deriv Θ)) (thPhi Θ) (thG Θ) := by
  rw [integral_decomp (ψ' := ψ') (ζ := ζ) (a := a) (N := N) (E := E) (s := s) hΘ hφ hH hχ hχc ν
    hrf hJ hC hB hM hbd]
  unfold lqEllAt lqBdry lqBulk lqDiffC
  ring

end Slice
end TerminalFieldCoulomb.Hierarchy
