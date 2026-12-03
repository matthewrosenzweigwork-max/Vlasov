import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqInstanceArg


set_option linter.unusedSectionVars false

/-!
# Pointwise decomposition of the energy-identity integrand (`hier_smooth_regularity`, the corresponding source passage)
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey

section Pointwise

variable {k : ℕ}

/-- `F = e^φ H`. -/
noncomputable def expWt (φ H : (Fin k → Phase1) → ℝ) (z : Fin k → Phase1) : ℝ :=
  Real.exp (φ z) * H z

/-- The energy-identity test function `ψ = e^φ Θ'(e^φ H) χ`. -/
noncomputable def psiTest (φ H χ : (Fin k → Phase1) → ℝ) (Θ : ℝ → ℝ) (z : Fin k → Phase1) : ℝ :=
  Real.exp (φ z) * deriv Θ (expWt φ H z) * χ z

/-- `G(r) = rΘ'(r) − Θ(r)` (`G' = rΘ''`). -/
noncomputable def thG (Θ : ℝ → ℝ) (r : ℝ) : ℝ := r * deriv Θ r - Θ r

/-- `Φ(r) = rΘ'(r) − 2Θ(r)` (`Φ' = rΘ'' − Θ'`). -/
noncomputable def thPhi (Θ : ℝ → ℝ) (r : ℝ) : ℝ := r * deriv Θ r - 2 * Θ r

theorem differentiable_deriv_of_contDiff_two {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ 2 Θ) :
    Differentiable ℝ (deriv Θ) := by
  have h : ContDiff ℝ (1 + 1) Θ := by norm_num; exact hΘ
  exact ((contDiff_succ_iff_deriv.1 h).2.2).differentiable (by norm_num)

theorem hasDerivAt_thG {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ 2 Θ) (r : ℝ) :
    HasDerivAt (thG Θ) (r * deriv (deriv Θ) r) r := by
  have h1 := differentiable_deriv_of_contDiff_two hΘ
  have h0 : Differentiable ℝ Θ := hΘ.differentiable (by norm_num)
  have := (((hasDerivAt_id r).mul (h1 r).hasDerivAt).sub (h0 r).hasDerivAt)
  unfold thG
  convert this using 1
  all_goals first | (funext x; simp) | (simp only [id]; ring)

theorem hasDerivAt_thPhi {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ 2 Θ) (r : ℝ) :
    HasDerivAt (thPhi Θ) (r * deriv (deriv Θ) r - deriv Θ r) r := by
  have h1 := differentiable_deriv_of_contDiff_two hΘ
  have h0 : Differentiable ℝ Θ := hΘ.differentiable (by norm_num)
  have := (((hasDerivAt_id r).mul (h1 r).hasDerivAt).sub ((h0 r).hasDerivAt.const_mul 2))
  unfold thPhi
  convert this using 1
  all_goals first | (funext x; simp) | (simp only [id]; ring)

theorem hasFDerivAt_expWt {φ H : (Fin k → Phase1) → ℝ} {Z : Fin k → Phase1}
    (hφ : DifferentiableAt ℝ φ Z) (hH : DifferentiableAt ℝ H Z) :
    HasFDerivAt (expWt φ H) (Real.exp (φ Z) • fderiv ℝ H Z +
      H Z • (Real.exp (φ Z) • fderiv ℝ φ Z)) Z :=
  (hφ.hasFDerivAt.exp).mul hH.hasFDerivAt

theorem fderiv_thPhi_comp {φ H : (Fin k → Phase1) → ℝ} {Z : Fin k → Phase1} {Θ : ℝ → ℝ}
    (hΘ : ContDiff ℝ 2 Θ) (hφ : DifferentiableAt ℝ φ Z) (hH : DifferentiableAt ℝ H Z)
    (v : Fin k → Phase1) :
    fderiv ℝ (fun z => thPhi Θ (expWt φ H z)) Z v =
      (expWt φ H Z * deriv (deriv Θ) (expWt φ H Z) - deriv Θ (expWt φ H Z)) *
        fderiv ℝ (expWt φ H) Z v := by
  have := (hasDerivAt_thPhi hΘ (expWt φ H Z)).comp_hasFDerivAt Z (hasFDerivAt_expWt hφ hH)
  rw [show (fun z => thPhi Θ (expWt φ H z)) = thPhi Θ ∘ expWt φ H from rfl, this.fderiv]
  simp [(hasFDerivAt_expWt hφ hH).fderiv]
  ring

theorem fderiv_thG_comp_mul {φ H χ : (Fin k → Phase1) → ℝ} {Z : Fin k → Phase1} {Θ : ℝ → ℝ}
    (hΘ : ContDiff ℝ 2 Θ) (hφ : DifferentiableAt ℝ φ Z) (hH : DifferentiableAt ℝ H Z)
    (hχ : DifferentiableAt ℝ χ Z) (v : Fin k → Phase1) :
    fderiv ℝ (fun z => χ z * thG Θ (expWt φ H z)) Z v =
      χ Z * (expWt φ H Z * deriv (deriv Θ) (expWt φ H Z) * fderiv ℝ (expWt φ H) Z v) +
        thG Θ (expWt φ H Z) * fderiv ℝ χ Z v := by
  have h1 := (hasDerivAt_thG hΘ (expWt φ H Z)).comp_hasFDerivAt Z (hasFDerivAt_expWt hφ hH)
  have := hχ.hasFDerivAt.mul h1
  rw [show (fun z => χ z * thG Θ (expWt φ H z)) = χ * (thG Θ ∘ expWt φ H) from rfl, this.fderiv]
  simp [(hasFDerivAt_expWt hφ hH).fderiv]
  ring

theorem hasFDerivAt_psiTest {φ H χ : (Fin k → Phase1) → ℝ} {Z : Fin k → Phase1} {Θ : ℝ → ℝ}
    (hΘ : ContDiff ℝ 2 Θ) (hφ : DifferentiableAt ℝ φ Z) (hH : DifferentiableAt ℝ H Z)
    (hχ : DifferentiableAt ℝ χ Z) (v : Fin k → Phase1) :
    fderiv ℝ (psiTest φ H χ Θ) Z v =
      Real.exp (φ Z) * deriv Θ (expWt φ H Z) * χ Z * fderiv ℝ φ Z v +
      Real.exp (φ Z) * deriv (deriv Θ) (expWt φ H Z) * χ Z * fderiv ℝ (expWt φ H) Z v +
      Real.exp (φ Z) * deriv Θ (expWt φ H Z) * fderiv ℝ χ Z v := by
  have h1 := (differentiable_deriv_of_contDiff_two hΘ (expWt φ H Z)).hasDerivAt.comp_hasFDerivAt Z
    (hasFDerivAt_expWt hφ hH)
  have := ((hφ.hasFDerivAt.exp).mul h1).mul hχ.hasFDerivAt
  have e : psiTest φ H χ Θ = ((fun x => Real.exp (φ x)) * (deriv Θ ∘ expWt φ H)) * χ := rfl
  rw [e, this.fderiv]
  simp [(hasFDerivAt_expWt hφ hH).fderiv]
  ring

theorem apply_fluxA (ν : ℝ) (H : (Fin k → Phase1) → ℝ) (rf Z : Fin k → Phase1)
    (J C : Fin k → Space) (g : (Fin k → Phase1) →L[ℝ] ℝ) :
    g (fluxA ν H rf Z J C) = H Z * g rf -
      ν * ∑ i, ∑ c, fderiv ℝ H Z (velBasis i c) * g (velBasis i c) +
      g (∑ i, vIn i (J i + C i)) := by
  simp only [fluxA, map_add, map_sub, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]

theorem sum_aux1 (a η : Fin k → Fin 3 → ℝ) (e Hz : ℝ) :
    ∑ i, ∑ c, (e * η i c + Hz * (e * a i c)) ^ 2 =
      e ^ 2 * Hz ^ 2 * ∑ i, ∑ c, a i c ^ 2 + 2 * e ^ 2 * Hz * ∑ i, ∑ c, η i c * a i c +
        e ^ 2 * ∑ i, ∑ c, η i c ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring

theorem sum_aux2 (a η : Fin k → Fin 3 → ℝ) (e Hz : ℝ) :
    ∑ i, ∑ c, η i c * (e * η i c + Hz * (e * a i c)) =
      e * ∑ i, ∑ c, η i c ^ 2 + e * Hz * ∑ i, ∑ c, η i c * a i c := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring

theorem sum_aux3 (a η : Fin k → Fin 3 → ℝ) (e Hz p : ℝ) :
    ∑ i, ∑ c, p * (e * η i c + Hz * (e * a i c)) * a i c =
      p * e * ∑ i, ∑ c, η i c * a i c + p * e * Hz * ∑ i, ∑ c, a i c ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring

/-- **Pointwise decomposition of the energy-identity integrand** (the corresponding source passage; A46). For
`ψ = e^φ Θ'(F) χ`, `F = e^φ H`, at a point `Z`, `Dψ(A) + ψ B` equals the sum of
(i) `χ ·` the dissipation, `φ`-transport and flux/source terms,
(ii) the exact-derivative terms `ν χ ∑ D(Φ∘F)(e_{ic}) Dφ(e_{ic})` (diffusion; integrated by parts
against `Δφ`) and `D(χ G∘F)(rf) − G(F) Dχ(rf)` (transport; `div rf = 0`),
(iii) the term `e^φ Θ'(F) Dχ(A)` carrying the cut-off derivative. Purely algebraic. -/
theorem pointwise_decomp {φ H χ : (Fin k → Phase1) → ℝ} {Z : Fin k → Phase1} {Θ : ℝ → ℝ}
    (hΘ : ContDiff ℝ 2 Θ) (hφ : DifferentiableAt ℝ φ Z) (hH : DifferentiableAt ℝ H Z)
    (hχ : DifferentiableAt ℝ χ Z) (ν : ℝ) (rf : Fin k → Phase1) (J C : Fin k → Space) (B : ℝ) :
    fderiv ℝ (psiTest φ H χ Θ) Z (fluxA ν H rf Z J C) + psiTest φ H χ Θ Z * B =
      χ Z * (-ν * deriv (deriv Θ) (expWt φ H Z) *
          ∑ i, ∑ c, (fderiv ℝ (expWt φ H) Z (velBasis i c)) ^ 2 +
        ν * expWt φ H Z * deriv Θ (expWt φ H Z) * ∑ i, ∑ c, (fderiv ℝ φ Z (velBasis i c)) ^ 2 +
        deriv Θ (expWt φ H Z) * expWt φ H Z * fderiv ℝ φ Z rf +
        Real.exp (φ Z) * deriv Θ (expWt φ H Z) * fderiv ℝ φ Z (∑ i, vIn i (J i + C i)) +
        Real.exp (φ Z) * deriv (deriv Θ) (expWt φ H Z) *
          fderiv ℝ (expWt φ H) Z (∑ i, vIn i (J i + C i)) +
        Real.exp (φ Z) * deriv Θ (expWt φ H Z) * B) +
      ν * χ Z * ∑ i, ∑ c, fderiv ℝ (fun z => thPhi Θ (expWt φ H z)) Z (velBasis i c) *
        fderiv ℝ φ Z (velBasis i c) +
      (fderiv ℝ (fun z => χ z * thG Θ (expWt φ H z)) Z rf - thG Θ (expWt φ H Z) * fderiv ℝ χ Z rf) +
      Real.exp (φ Z) * deriv Θ (expWt φ H Z) * fderiv ℝ χ Z (fluxA ν H rf Z J C) := by
  have hF := (hasFDerivAt_expWt hφ hH).fderiv
  have hFv : ∀ v, fderiv ℝ (expWt φ H) Z v =
      Real.exp (φ Z) * fderiv ℝ H Z v + H Z * (Real.exp (φ Z) * fderiv ℝ φ Z v) := fun v => by
    rw [hF]; simp
  simp only [fderiv_thPhi_comp hΘ hφ hH, fderiv_thG_comp_mul hΘ hφ hH hχ,
    hasFDerivAt_psiTest hΘ hφ hH hχ, apply_fluxA]
  simp only [psiTest, hFv]
  have hFZ : expWt φ H Z = Real.exp (φ Z) * H Z := rfl
  have L1 := sum_aux1 (fun i c => fderiv ℝ φ Z (velBasis i c))
    (fun i c => fderiv ℝ H Z (velBasis i c)) (Real.exp (φ Z)) (H Z)
  have L2 := sum_aux2 (fun i c => fderiv ℝ φ Z (velBasis i c))
    (fun i c => fderiv ℝ H Z (velBasis i c)) (Real.exp (φ Z)) (H Z)
  have L3 := sum_aux3 (fun i c => fderiv ℝ φ Z (velBasis i c))
    (fun i c => fderiv ℝ H Z (velBasis i c)) (Real.exp (φ Z)) (H Z)
    (expWt φ H Z * deriv (deriv Θ) (expWt φ H Z) - deriv Θ (expWt φ H Z))
  beta_reduce at L1 L2 L3
  rw [L1, L2, L3]
  rw [hFZ]
  ring

end Pointwise
end TerminalFieldCoulomb.Hierarchy
