import Mathlib
import TerminalFieldCoulomb.Cube.OccupationHoist

/-!
# Folding `R = o(N a³)` into the occupation bound (the corresponding source passage, the corresponding source passage)

Source: "`P(A_{s,t}(x) > C_1) ≤ C e^{-cNa³}` for a sufficiently large fixed `C₁`, since `R = o(Na³)` by
`cube:scales`".  Along the cube parameters `R = e^{L/100}`, `N a³ = e^{3L/4}` and
`cube_parameters` gives `R/(N a³) → 0` along `𝓕`.

* `occ_cube_sixteen_le_half`: `16 R ≤ N a³ / 2` eventually along `𝓕`.
* `occ_cube_tail_fold`: hence any bound `P S ≤ 2e^{16R - N a³}` eventually along `𝓕` is
  `P S ≤ 2 e^{-N a³/2}`.
-/

namespace TerminalFieldCoulomb.Cube

open Filter Topology MeasureTheory
open scoped ENNReal
open TerminalFieldCoulomb.Prep

/-- `16 R ≤ N a³/2` eventually along `𝓕` (`R = o(N a³)`). -/
theorem occ_cube_sixteen_le_half {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (h𝓕 : 𝓕 ≤ atTop) (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    ∀ᶠ N in 𝓕, 16 * RParam N (ν N) ≤ ((N : ℝ) * aC N (ν N) ^ 3) / 2 := by
  have hlim := (cube_parameters hpos h𝓕 hL hcond).2
  obtain ⟨-, -, -, hRo, -⟩ := hlim
  have hA : ∀ᶠ N : ℕ in 𝓕, 0 < (N : ℝ) * aC N (ν N) ^ 3 := by
    filter_upwards [Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N hN
    rw [N_mul_a_cube hN]; exact Real.exp_pos _
  exact occ_sixteen_le_half (R := fun N => RParam N (ν N))
    (A := fun N => (N : ℝ) * aC N (ν N) ^ 3) hA hRo

/-- The folded tail: eventually along `𝓕`, `2e^{16R - N a³} ≤ 2e^{-N a³/2}` (as `ℝ≥0∞`). -/
theorem occ_cube_tail_fold {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (h𝓕 : 𝓕 ≤ atTop) (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    ∀ᶠ N in 𝓕, ENNReal.ofReal (2 * Real.exp (16 * RParam N (ν N) - (N : ℝ) * aC N (ν N) ^ 3)) ≤
      ENNReal.ofReal (2 * Real.exp (-((N : ℝ) * aC N (ν N) ^ 3 / 2))) := by
  filter_upwards [occ_cube_sixteen_le_half hpos h𝓕 hL hcond] with N hN
  exact occ_two_exp_le_half hN

end TerminalFieldCoulomb.Cube
