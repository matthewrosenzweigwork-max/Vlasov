import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxRelabel
import TerminalFieldCoulomb.Hierarchy.AcceptanceReg

/-!
# Symmetry of the prepared density (`cmp_marked_eq`, input of the corresponding source passage)

The prepared initial density `G_N⁰ = p⁻¹ f₀^{⊗N} · acceptFactor` (the corresponding source passage, `prepared_density_C1c`)
is invariant under relabelling, on the carrier `Fin N → Phase` of `prepared_density_C1c`
(`preparedDensity_perm`) and in the phase-space coordinates `PS N` of the auxiliary system
(`preparedDensityPS_relabel`): `f₀^{⊗N}` is a product over the labels and the acceptance factor
is symmetric (`acceptFactor_perm`).  This discharges the hypothesis `hG₀σ` of `cmp_marked_eq`.
-/

namespace TerminalFieldCoulomb.Hierarchy

open TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Prep

variable {N : ℕ}

theorem preparedDensity_perm (χ η : ℝ → ℝ) (R p : ℝ) (f₀ : Phase → ℝ) (σ : Equiv.Perm (Fin N))
    (z : Fin N → Phase) :
    p⁻¹ * (∏ i, f₀ (z (σ i))) * acceptFactor χ η R N (fun i => (z (σ i)).pos) =
      p⁻¹ * (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos) := by
  rw [Equiv.prod_comp σ (fun i => f₀ (z i)),
    acceptFactor_perm χ η R σ (fun i => (z i).pos)]

/-- The prepared density in the phase-space coordinates `(x, v) ∈ PS N`. -/
noncomputable def preparedDensityPS (χ η : ℝ → ℝ) (R p : ℝ) (f₀ : Phase → ℝ) (y : PS N) : ℝ :=
  p⁻¹ * (∏ i, f₀ (phase (y.1 i) (y.2 i))) * acceptFactor χ η R N y.1

theorem preparedDensityPS_relabel (χ η : ℝ → ℝ) (R p : ℝ) (f₀ : Phase → ℝ)
    (σ : Equiv.Perm (Fin N)) (y : PS N) :
    preparedDensityPS χ η R p f₀ (relabel σ y) = preparedDensityPS χ η R p f₀ y := by
  unfold preparedDensityPS
  simp only [relabel_apply]
  rw [Equiv.prod_comp σ (fun i => f₀ (phase (y.1 i) (y.2 i))), acceptFactor_perm χ η R σ y.1]

end TerminalFieldCoulomb.Hierarchy
