import Mathlib
import TerminalFieldCoulomb.Cube.OccupationExpand

/-!
# Occupation bound: exponential moment and tail at `s = t` (supporting estimate `cube_occupation`, the corresponding source passage--the corresponding source passage)

Source (the corresponding source passage--the corresponding source passage): "Expand the product of `1+(e^{U/M_a}-1)` over all labels … imply
`E e^{N A_{s,t}(x)/M_a} ≤ 2e^{16R}(1+C/M_a)^N ≤ 2e^{16R+CN/M_a}`.  Thus
`P(A_{s,t}(x) > C_1) ≤ C e^{-cNa³}` for a sufficiently large fixed `C_1`, since `R = o(Na³)`.
The bound holds for `s = t` too."

`occ_tail_of_moments` is this chain for `U = φ_a(x - ·)` (the case `s = t`, `A_{s,s} = φ_a * μ_s^x`),
from the `k`-particle moment bound `hk` (supplied by `occupation_kparticle`), with
`M_a = C₀ a^{-3}`, `φ ≤ C₀`, and the premise `a^{-3/q} ≤ e²` of `cube_parameters`.  The constant is
explicit: `occC1 C₀ Bs`, independent of `N, a, q, R`.  The bound is
`P(A_{s,s}(x) > occC1) ≤ 2 e^{16R - N a³}`, which is `≤ 2 e^{-c N a³}` once `R = o(N a³)`.
`φ_a = mollScale φ a` (the test mollifier `φ` of A92/A94; `ψ` plays no role here).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Finset Filter Topology
open scoped ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential

/-- The explicit large constant `C₁` of the corresponding source passage. -/
noncomputable def occC1 (C0 Bs : ℝ) : ℝ :=
  C0 * (Bs * (Real.exp 1 - 1) * max 1 (Comparison.cSigma.toReal / C0) * Real.exp 2 + 1)

/-- A sup bound for a radial mollifier, `1 ≤ C₀`. -/
theorem occ_exists_bound {φ : Space → ℝ} (hφ : IsRadialMollifier φ) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ y, φ y ≤ C0 := by
  obtain ⟨M, hM⟩ := hφ.exists_bound_mollScale (a := 1) one_pos
  refine ⟨max 1 M, le_max_left _ _, fun y => ?_⟩
  have := hM y
  rw [mollScale_one] at this
  exact (le_abs_self _).trans (this.trans (le_max_right _ _))

theorem occ_lintegral_mollScale {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ y, ENNReal.ofReal (mollScale φ a y) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hφ.integrable_mollScale ha)
    (ae_of_all _ (hφ.mollScale_nonneg ha)), hφ.integral_mollScale ha, ENNReal.ofReal_one]

end TerminalFieldCoulomb.Cube
