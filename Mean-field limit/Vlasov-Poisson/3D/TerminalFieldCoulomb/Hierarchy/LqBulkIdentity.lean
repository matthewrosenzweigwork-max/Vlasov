import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierFixedChi
import TerminalFieldCoulomb.Hierarchy.FluxForm

/-!
# The bulk integrand of the `L^q` identity as `q · lqRHSDens` (nodes `cmp_norm_ineq`,
`hier_smooth_regularity`; the corresponding source passage, the corresponding source passage)

* `velSlot L i = ∇_{vᵢ} L ∈ Space` (Riesz representative of `L ∘ vIn i`), with
  `sum_sq_apply_velBasis` (`∑_c (L e_{ic})² = |∇_{vᵢ}L|²`) and `apply_sum_vIn`.
* `lqBulk_eq_q_lqRHSDens`: the `χ`-bulk of `pointwise_decomp` at `Θ(r) = r^q`, plus the bulk of
  the diffusion integration by parts, equals `q · lqRHSDens` with `gFᵢ = ∇_{vᵢ}F`,
  `pφᵢ = ∇_{vᵢ}φ`, `PJ = e^φ J`, `PC = e^φ C`, `β` the weight bracket, `S₁ + S₂ + S₃ = e^φ B`;
  `lqBulk_eq_q_lqRHSDens'`: the same with `pΦ(F) = (q − 2)F^q` (the corrected bulk `a′`, A50/B1).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped RealInnerProductSpace

section Velocity

variable {k : ℕ}

/-- `∇_{vᵢ}` of a linear form `L` on `Fin k → Phase1`, as a vector of `Space`. -/
noncomputable def velSlot (L : (Fin k → Phase1) →L[ℝ] ℝ) (i : Fin k) : Space :=
  (InnerProductSpace.toDual ℝ Space).symm (L.comp (vIn i))

theorem inner_velSlot (L : (Fin k → Phase1) →L[ℝ] ℝ) (i : Fin k) (X : Space) :
    ⟪velSlot L i, X⟫ = L (vIn i X) := by
  simp [velSlot, InnerProductSpace.toDual_symm_apply]

theorem velBasis_eq_vIn (i : Fin k) (c : Fin 3) :
    velBasis i c = vIn i (EuclideanSpace.single c 1) := rfl

theorem apply_velBasis (L : (Fin k → Phase1) →L[ℝ] ℝ) (i : Fin k) (c : Fin 3) :
    L (velBasis i c) = velSlot L i c := by
  rw [velBasis_eq_vIn, ← inner_velSlot, EuclideanSpace.inner_single_right]
  simp

/-- `∑_c (L e_{ic})² = |∇_{vᵢ} L|²`. -/
theorem sum_sq_apply_velBasis (L : (Fin k → Phase1) →L[ℝ] ℝ) (i : Fin k) :
    ∑ c, (L (velBasis i c)) ^ 2 = ‖velSlot L i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [apply_velBasis]

/-- `L(∑ᵢ vIn i Xᵢ) = ∑ᵢ ⟨∇_{vᵢ} L, Xᵢ⟩`. -/
theorem apply_sum_vIn (L : (Fin k → Phase1) →L[ℝ] ℝ) (X : Fin k → Space) :
    L (∑ i, vIn i (X i)) = ∑ i, ⟪velSlot L i, X i⟫ := by
  simp [map_sum, inner_velSlot]

end Velocity

section Bulk

variable {k : ℕ}

/-- **The bulk integrand of the `L^q` identity is `q · lqRHSDens`** (the corresponding source passage, the corresponding source passage). At a
point `Z`, for `F = e^φ H` (`F(Z) ≥ 0`), `DF = DF(Z)`, `Dφ = Dφ(Z)`, `D²φ = D²φ(Z)`, the `χ`-bulk
of `pointwise_decomp` with `Θ(r) = r^q` (`Θ' = q r^{q−1}`, `Θ'' = q(q − 1) r^{q−2}`,
`Φ(r) = rΘ'(r) − 2Θ(r)`), plus the bulk `−ν Φ(F) ∑ D²φ(e_{ic}, e_{ic})` of the diffusion
integration by parts (`integral_diffusion_term`), equals `q · lqRHSDens` with
`gFᵢ = ∇_{vᵢ}F`, `pφᵢ = ∇_{vᵢ}φ`, `PJᵢ = e^φ Jᵢ`, `PCᵢ = e^φ Cᵢ`, the bracket
`β = Dφ(rf) + ν∑|∇_{vᵢ}φ|² − ν(1 − 2/q)∑ D²φ(e_{ic}, e_{ic})` and `S₁ + S₂ + S₃ = e^φ B`.
Purely algebraic. -/
theorem lqBulk_eq_q_lqRHSDens {ν q : ℝ} (hq : 2 ≤ q) {X : Type*}
    (F eφ B S1 S2 S3 : X → ℝ) (DF Dφ : X → (Fin k → Phase1) →L[ℝ] ℝ)
    (D2φ : X → (Fin k → Phase1) →L[ℝ] (Fin k → Phase1) →L[ℝ] ℝ)
    (rf : X → Fin k → Phase1) (J C : X → Fin k → Space) (Z : X) (hF : 0 ≤ F Z)
    (hS : eφ Z * B Z = S1 Z + S2 Z + S3 Z) :
    -ν * (q * (q - 1) * F Z ^ (q - 2)) * ∑ i, ∑ c, (DF Z (velBasis i c)) ^ 2 +
        ν * F Z * (q * F Z ^ (q - 1)) * ∑ i, ∑ c, (Dφ Z (velBasis i c)) ^ 2 +
        q * F Z ^ (q - 1) * F Z * Dφ Z (rf Z) +
        eφ Z * (q * F Z ^ (q - 1)) * Dφ Z (∑ i, vIn i (J Z i + C Z i)) +
        eφ Z * (q * (q - 1) * F Z ^ (q - 2)) * DF Z (∑ i, vIn i (J Z i + C Z i)) +
        eφ Z * (q * F Z ^ (q - 1)) * B Z -
      ν * (F Z * (q * F Z ^ (q - 1)) - 2 * F Z ^ q) *
        ∑ i, ∑ c, D2φ Z (velBasis i c) (velBasis i c) =
    q * lqRHSDens ν q F (fun i x => velSlot (DF x) i) (fun i x => velSlot (Dφ x) i)
      (fun i x => eφ x • J x i) (fun i x => eφ x • C x i)
      (fun x => Dφ x (rf x) + ν * ∑ i, ‖velSlot (Dφ x) i‖ ^ 2 -
        ν * (1 - 2 / q) * ∑ i, ∑ c, D2φ x (velBasis i c) (velBasis i c)) S1 S2 S3 Z := by
  have hq0 : q ≠ 0 := by linarith
  have hF1 : F Z ^ (q - 1) * F Z = F Z ^ q := by
    rw [← Real.rpow_add_one' hF (by linarith)]; ring_nf
  simp only [sum_sq_apply_velBasis, apply_sum_vIn, lqRHSDens, ← smul_add, inner_smul_right]
  have e1 : ∑ i, ((q - 1) * F Z ^ (q - 2) * (eφ Z * ⟪velSlot (DF Z) i, J Z i + C Z i⟫) +
      F Z ^ (q - 1) * (eφ Z * ⟪velSlot (Dφ Z) i, J Z i + C Z i⟫)) =
      (q - 1) * F Z ^ (q - 2) * eφ Z * ∑ i, ⟪velSlot (DF Z) i, J Z i + C Z i⟫ +
        F Z ^ (q - 1) * eφ Z * ∑ i, ⟪velSlot (Dφ Z) i, J Z i + C Z i⟫ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, ← hS]
  have e2 : F Z * (q * F Z ^ (q - 1)) = q * F Z ^ q := by rw [← hF1]; ring
  rw [e2]
  field_simp
  rw [← hF1]
  ring

/-- `lqBulk_eq_q_lqRHSDens` with the limit diffusion profile written as `pΦ(F) = (q − 2)F^q`
(the corrected bulk `a′ = lqA − ν∑ D²φ(e_{ic}, e_{ic}) pΦ(F)` of A50/B1):
`−ν(q − 2)F^q Δ_Vφ = q · (−ν(1 − 2/q))F^q Δ_Vφ`. -/
theorem lqBulk_eq_q_lqRHSDens' {ν q : ℝ} (hq : 2 ≤ q) {X : Type*}
    (F eφ B S1 S2 S3 : X → ℝ) (DF Dφ : X → (Fin k → Phase1) →L[ℝ] ℝ)
    (D2φ : X → (Fin k → Phase1) →L[ℝ] (Fin k → Phase1) →L[ℝ] ℝ)
    (rf : X → Fin k → Phase1) (J C : X → Fin k → Space) (Z : X) (hF : 0 ≤ F Z)
    (hS : eφ Z * B Z = S1 Z + S2 Z + S3 Z) :
    -ν * (q * (q - 1) * F Z ^ (q - 2)) * ∑ i, ∑ c, (DF Z (velBasis i c)) ^ 2 +
        ν * F Z * (q * F Z ^ (q - 1)) * ∑ i, ∑ c, (Dφ Z (velBasis i c)) ^ 2 +
        q * F Z ^ (q - 1) * F Z * Dφ Z (rf Z) +
        eφ Z * (q * F Z ^ (q - 1)) * Dφ Z (∑ i, vIn i (J Z i + C Z i)) +
        eφ Z * (q * (q - 1) * F Z ^ (q - 2)) * DF Z (∑ i, vIn i (J Z i + C Z i)) +
        eφ Z * (q * F Z ^ (q - 1)) * B Z -
      ν * (∑ i, ∑ c, D2φ Z (velBasis i c) (velBasis i c)) * ((q - 2) * F Z ^ q) =
    q * lqRHSDens ν q F (fun i x => velSlot (DF x) i) (fun i x => velSlot (Dφ x) i)
      (fun i x => eφ x • J x i) (fun i x => eφ x • C x i)
      (fun x => Dφ x (rf x) + ν * ∑ i, ‖velSlot (Dφ x) i‖ ^ 2 -
        ν * (1 - 2 / q) * ∑ i, ∑ c, D2φ x (velBasis i c) (velBasis i c)) S1 S2 S3 Z := by
  rw [← lqBulk_eq_q_lqRHSDens hq F eφ B S1 S2 S3 DF Dφ D2φ rf J C Z hF hS]
  have hF1 : F Z ^ (q - 1) * F Z = F Z ^ q := by
    rw [← Real.rpow_add_one' hF (by linarith)]; ring_nf
  have e : F Z * (q * F Z ^ (q - 1)) - 2 * F Z ^ q = (q - 2) * F Z ^ q := by
    rw [← hF1]; ring
  rw [e]; ring

end Bulk

end TerminalFieldCoulomb.Hierarchy
