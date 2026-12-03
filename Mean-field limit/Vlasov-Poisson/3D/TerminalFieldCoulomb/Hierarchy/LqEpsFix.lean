import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqEpsTime

/-!
# Corrected bulk/boundary split of the fixed-`χ` identity (`hier_smooth_regularity`, the corresponding source passage; A50/B1)

In the registered `lqBd` the diffusion term is `-ν ∑ (Dχ(e)Dφ(e) + χ D²φ(e,e)) Φ(F)`; the summand
`χ D²φ(e,e) Φ(F)` does NOT carry `Dχ`, so it belongs to the bulk. This file re-splits:

* `lqA'` : the bulk integrand `lqA − ν ∑ D²φ(e,e) Φ(F)` (it contains the `D²φ` diffusion term);
* `lqBd'` : the boundary integrand, whose diffusion part is only `−ν ∑ Dχ(e)Dφ(e) Φ(F)`.

`chi_lqA_add_lqBd_eq'` : `χ · lqA + lqBd = χ · lqA' + lqBd'` pointwise, and `lq_fixed_chi_limit'` is
the registered `lq_fixed_chi_limit` with the integrand `χ · lqA' + lqBd'` (limit scalar families).
The docstrings of the registered `lqA`/`lqBd` are inaccurate on this point; they are not edited.
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Fix

variable {k : ℕ} {ψ : Space → ℝ} {ζ a : ℝ} {N : ℕ} {E : ℝ → Space → Space}

/-- **Corrected bulk integrand** `a'(r, ·) = lqA − ν ∑_{i,c} D²φ(e_{ic}, e_{ic}) Φ(F)`: every term not
carrying `Dχ` (`p₁ = Θ'`, `p₂ = Θ''`, `pΦ = Φ_Θ`; `F = e^φ H`). -/
noncomputable def lqA' (ν : ℝ) (φ H : (Fin k → Phase1) → ℝ) (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ) (p₁ p₂ pΦ : ℝ → ℝ)
    (Z : Fin k → Phase1) : ℝ :=
  lqA ν φ H rf J C B p₁ p₂ Z -
    ν * ∑ i, ∑ c, fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c) * pΦ (expWt φ H Z)

/-- **Corrected boundary integrand** `bd'(χ; r, ·)`: only terms carrying `Dχ`: the diffusion
`−ν ∑ Dχ(e)Dφ(e) Φ(F)`, the transport `−G(F) Dχ(rf)` and the cut-off `e^φ Θ'(F) Dχ(A)`. -/
noncomputable def lqBd' (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (p₁ pΦ pG : ℝ → ℝ) (Z : Fin k → Phase1) : ℝ :=
  -ν * (∑ i, ∑ c, (fderiv ℝ χ Z (velBasis i c) * fderiv ℝ φ Z (velBasis i c)) *
      pΦ (expWt φ H Z)) -
    pG (expWt φ H Z) * fderiv ℝ χ Z (rf Z) +
    Real.exp (φ Z) * p₁ (expWt φ H Z) * fderiv ℝ χ Z (fluxA ν H (rf Z) Z (J Z) (C Z))

/-- The pointwise re-split `χ · lqA + lqBd = χ · lqA' + lqBd'`. -/
theorem chi_lqA_add_lqBd_eq' (ν : ℝ) (φ H χ : (Fin k → Phase1) → ℝ)
    (rf : (Fin k → Phase1) → Fin k → Phase1)
    (J C : (Fin k → Phase1) → Fin k → Space) (B : (Fin k → Phase1) → ℝ) (p₁ p₂ pΦ pG : ℝ → ℝ)
    (Z : Fin k → Phase1) :
    χ Z * lqA ν φ H rf J C B p₁ p₂ Z + lqBd ν φ H χ rf J C p₁ pΦ pG Z =
      χ Z * lqA' ν φ H rf J C B p₁ p₂ pΦ Z + lqBd' ν φ H χ rf J C p₁ pΦ pG Z := by
  have h : ∑ i : Fin k, ∑ c : Fin 3, lqDiffC φ χ i c Z * pΦ (expWt φ H Z) =
      (∑ i : Fin k, ∑ c : Fin 3, (fderiv ℝ χ Z (velBasis i c) * fderiv ℝ φ Z (velBasis i c)) *
        pΦ (expWt φ H Z)) +
      χ Z * ∑ i : Fin k, ∑ c : Fin 3,
        fderiv ℝ (fderiv ℝ φ) Z (velBasis i c) (velBasis i c) * pΦ (expWt φ H Z) := by
    simp only [lqDiffC, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  unfold lqA' lqBd' lqBd
  rw [h]
  ring

/-- The corrected inner integral `∫ (χ · a' + bd')`. -/
noncomputable def lqEllInt' (ν : ℝ) (φ χ : (Fin k → Phase1) → ℝ) (ψ : Space → ℝ) (ζ a : ℝ) (N : ℕ)
    (E : ℝ → Space → Space) (Hc : ℝ → (Fin k → Phase1) → ℝ)
    (Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space) (Bc : ℝ → (Fin k → Phase1) → ℝ)
    (p₁ p₂ pΦ pG : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ z, (χ z * lqA' ν φ (Hc r) (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r) p₁ p₂ pΦ z +
    lqBd' ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) p₁ pΦ pG z)

theorem lqEllInt'_eq (ν : ℝ) (φ χ : (Fin k → Phase1) → ℝ) (Hc : ℝ → (Fin k → Phase1) → ℝ)
    (Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space) (Bc : ℝ → (Fin k → Phase1) → ℝ)
    (p₁ p₂ pΦ pG : ℝ → ℝ) (r : ℝ) :
    lqEllInt' ν φ χ ψ ζ a N E Hc Jc Cc Bc p₁ p₂ pΦ pG r =
      lqEllInt ν φ χ ψ ζ a N E Hc Jc Cc Bc p₁ p₂ pΦ pG r := by
  unfold lqEllInt' lqEllInt
  exact integral_congr_ae (Eventually.of_forall fun Z =>
    (chi_lqA_add_lqBd_eq' ν φ (Hc r) χ _ (Jc r) (Cc r) (Bc r) _ _ _ _ Z).symm)

/-- **The fixed-`χ` limit identity with the corrected split**: `lq_fixed_chi_limit` with RHS
integrand `χ · lqA' + lqBd'` (limit scalar families `p₁ = q x^{q-1}`, `p₂ = q(q-1)x^{q-2}`,
`pΦ = (q-2) x^q`, `pG = (q-1) x^q`). -/
theorem lq_fixed_chi_limit' {T ν : ℝ} (hT : 0 ≤ T) (hψ : IsRadialMollifier ψ) (hζ : 0 < ζ) (ha : 0 < a)
    (hE : Continuous (uncurry E))
    {Hc : ℝ → (Fin k → Phase1) → ℝ} {Jc Cc : ℝ → (Fin k → Phase1) → Fin k → Space}
    {Bc Mc : ℝ → (Fin k → Phase1) → ℝ}
    (hHc : Continuous (uncurry Hc))
    (hHd : Continuous fun p : ℝ × (Fin k → Phase1) => fderiv ℝ (Hc p.1) p.2)
    (hH2 : ∀ s, ContDiff ℝ 2 (Hc s)) (hH0 : ∀ s ∈ Icc 0 T, ∀ Z, 0 ≤ Hc s Z)
    (hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Jc p.1 p.2 i)
    (hCm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase1) => Cc p.1 p.2 i)
    (hBm : Measurable fun p : ℝ × (Fin k → Phase1) => Bc p.1 p.2)
    (hMc : Continuous (uncurry Mc))
    (hbd : ∀ r ∈ Icc 0 T, ∀ᵐ Z ∂(volume : Measure (Fin k → Phase1)),
      (∀ i, ‖Jc r Z i‖ ≤ Mc r Z ∧ ‖Cc r Z i‖ ≤ Mc r Z) ∧ |Bc r Z| ≤ Mc r Z)
    {φ χ : (Fin k → Phase1) → ℝ} (hφ : ContDiff ℝ 2 φ) (hχ : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) {q : ℝ} (hq : 2 ≤ q)
    (hpre : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      (∫ z, χ z * thetaEps q ε (Real.exp (φ z) * Hc t z)) -
          ∫ z, χ z * thetaEps q ε (Real.exp (φ z) * Hc 0 z) =
        ∫ r in Ioc 0 t, lqEllAt ν φ (Hc r) χ (retField ψ ζ a N E r) (Jc r) (Cc r) (Bc r)
          (thP1 q ε) (thP2 q ε) (thPΦ q ε) (thPG q ε))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ z, χ z * (Real.exp (φ z) * Hc t z) ^ q) - ∫ z, χ z * (Real.exp (φ z) * Hc 0 z) ^ q =
      ∫ r in Ioc 0 t, lqEllInt' ν φ χ ψ ζ a N E Hc Jc Cc Bc (fun x => q * x ^ (q - 1))
        (fun x => q * (q - 1) * x ^ (q - 2)) (fun x => (q - 2) * x ^ q)
        (fun x => (q - 1) * x ^ q) r := by
  rw [lq_fixed_chi_limit hT hψ hζ ha hE hHc hHd hH2 hH0 hJm hCm hBm hMc hbd hφ hχ hχc hq hpre ht]
  exact setIntegral_congr_fun measurableSet_Ioc fun r _ => (lqEllInt'_eq ..).symm

end Fix

end TerminalFieldCoulomb.Hierarchy
