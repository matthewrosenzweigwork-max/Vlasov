import Mathlib
import TerminalFieldCoulomb.Cube.Parameters
import TerminalFieldCoulomb.Cube.CubeCoeffEventually
import TerminalFieldCoulomb.Comparison.KernelLp

/-!
# Eventual scalar facts for the cube family producer (5c item i7, items 6--8, 10, 12; the corresponding source passage--the corresponding source passage)

Along `𝓕`, at the cube scales: `a < 1`, `4 ≤ q`, `ν ≤ 1`, `q b² ≤ ν`, `b > 0`,
`a^{-3/q} ≤ e²`, `log (2/a) ≤ J`, `κ = a^{1-3/q}` is `Comparison.kappa a q`, and for every
`Ch ≥ 0`, `|d| (Ch a⁻²) ≤ 1` for `d = ±dC` (so the exponential mark `e^{d(g-m)}` is in `[e^{-2}, e²]`).
-/

namespace TerminalFieldCoulomb.Cube

open Filter Topology
open TerminalFieldCoulomb.Prep

variable {ν : ℕ → ℝ} {𝓕 : Filter ℕ}

theorem kappaC_eq_comparison (N : ℕ) (ν : ℝ) :
    kappaC N ν = Comparison.kappa (aC N ν) (qC N : ℝ) := rfl

/-- `log (2/a) ≤ J` at the cube scales (`a = e^{L/4 - J/3} ≥ e^{-J/3}`, `J ≥ 4`, `L > 0`). -/
theorem log_two_div_aC_le {N : ℕ} {ν : ℝ} (hN : 1 ≤ N) (hL : 0 < Lc N ν) (hJ : 4 ≤ Jc N) :
    Real.log (2 / aC N ν) ≤ Jc N := by
  have ha := aC_pos (ν := ν) hN
  rw [Real.log_div (by norm_num) ha.ne', aC_eq hN, Real.log_exp]
  have := Real.log_two_lt_d9
  linarith

theorem abs_d_mul_le_one_of_pm {N : ℕ} {ν : ℝ} (hN : 1 ≤ N) {d Ch : ℝ}
    (hd : d = dC N ν ∨ d = -dC N ν) (hsm : Ch * Real.exp (-(7 * Lc N ν / 8)) ≤ 1) :
    |d| * (Ch * (aC N ν ^ 2)⁻¹) ≤ 1 := by
  have := abs_d_mul_inv_sq hN hd
  calc |d| * (Ch * (aC N ν ^ 2)⁻¹) = Ch * (|d| * (aC N ν ^ 2)⁻¹) := by ring
    _ ≤ 1 := by rw [this]; exact hsm

/-- The eventual scalar facts along `𝓕`. -/
theorem cube_absorbed_scalars_eventually (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    (Ch : ℝ) :
    ∀ᶠ N in 𝓕, 1 ≤ N ∧ 0 < aC N (ν N) ∧ aC N (ν N) < 1 ∧ (4 : ℝ) ≤ qC N ∧ 0 < ν N ∧
      ν N ≤ 1 ∧ (qC N : ℝ) * bC N (ν N) ^ 2 ≤ ν N ∧ 0 < bC N (ν N) ∧
      aC N (ν N) ^ (-3 / (qC N : ℝ)) ≤ Real.exp 2 ∧
      Real.log (2 / aC N (ν N)) ≤ Jc N ∧
      (∀ d : ℝ, (d = dC N (ν N) ∨ d = -dC N (ν N)) → |d| * (Ch * (aC N (ν N) ^ 2)⁻¹) ≤ 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h7, -⟩ := cube_parameters_limits hpos h𝓕 hL hcond
  have hsm : ∀ᶠ N in 𝓕, Ch * Real.exp (-(7 * Lc N (ν N) / 8)) ≤ 1 := by
    have := h7.const_mul Ch
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  filter_upwards [cube_parameters_eventually hpos h𝓕 hL hcond, hsm,
    Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N h hs hN1
  obtain ⟨hLp, -, ha, ha1, -, hν1, hq4, hqJ, haq, -, -, -, hqb, -, -, -, -, -, -, -, -, -⟩ := h
  have hν := hpos N hN1
  have hq0 : (0 : ℝ) < qC N := by linarith
  refine ⟨hN1, ha, ha1, hq4, hν, hν1, ?_, ?_, haq, log_two_div_aC_le hN1 hLp (by linarith),
    fun d hd => abs_d_mul_le_one_of_pm hN1 hd hs⟩
  · rwa [div_le_one hν] at hqb
  · unfold bC; exact div_pos (Real.sqrt_pos.2 hν) hq0

end TerminalFieldCoulomb.Cube
