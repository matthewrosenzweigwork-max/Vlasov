import Mathlib
import TerminalFieldCoulomb.Prep.Parameters

/-!
# Cube-window parameters and their discharges (supporting estimate `cube_parameters`)

Source: `the manuscript`, Section 6 (`thm:cube`), eq `cube:scales` (the corresponding source passage) and the
discharges at the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage, the corresponding source passage.

With `H = N^{-1/3}`, `J = log N`, `L = log (N^{2/3} ν)`:
`a = H e^{L/4}`, `ϑ = H⁻¹ e^{-3L/8}`, `r = H e^{7L/16}`, `q = ⌊J⌋`, `b = √ν / q`,
`p = max (2, J^{2/3})`, `κ = a^{1 - 3/q}`, `|d| = ϑ / N` (`d = ± ϑ/N`), and `R = exp (Γ_N / 100)`
is the Section 2 parameter `Prep.RParam`, with `Γ_N = Prep.gammaN`.

**Index set.**  The source works on "the remaining indices" `L ≤ (log N)^{3/4}`.  All eventual
statements are therefore stated along an arbitrary filter `𝓕 ≤ atTop` on which
`L ≤ J^{3/4}` holds eventually (`cube_parameters`); the choice
`𝓕 = atTop ⊓ 𝓟 {N | L ≤ J^{3/4}}` is `cube_parameters_remaining`.

**Hypotheses** (as in the source): `ν_N > 0`, `cube:condition` in the form
`∃ c, 0 < c ∧ ∀ᶠ N, c < L / (log N)^{1/3}` (the source's `liminf > C_T'` with `C_T' ≥ 0`; the
threshold of `thm:cube` can and must be taken nonnegative, and the final discharge at the corresponding source passage uses
`C_T' = 16 (8 + C_v) > 0`), and `L ≤ (log N)^{3/4}` eventually along `𝓕`.
`ν_N → 0` is not needed (it follows from the other hypotheses).
-/

namespace TerminalFieldCoulomb.Cube

open Filter Topology
open TerminalFieldCoulomb.Prep

/-- `H = N^{-1/3}`. -/
noncomputable def Hc (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 3 : ℝ))
/-- `J = log N`. -/
noncomputable def Jc (N : ℕ) : ℝ := Real.log N
/-- `L = log (N^{2/3} ν)`. -/
noncomputable def Lc (N : ℕ) (ν : ℝ) : ℝ := Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν)
/-- `a = H e^{L/4}`. -/
noncomputable def aC (N : ℕ) (ν : ℝ) : ℝ := Hc N * Real.exp (Lc N ν / 4)
/-- `ϑ = H⁻¹ e^{-3L/8}`. -/
noncomputable def thetaC (N : ℕ) (ν : ℝ) : ℝ := (Hc N)⁻¹ * Real.exp (-(3 * Lc N ν / 8))
/-- `r = H e^{7L/16}`. -/
noncomputable def rC (N : ℕ) (ν : ℝ) : ℝ := Hc N * Real.exp (7 * Lc N ν / 16)
/-- `q = ⌊J⌋`. -/
noncomputable def qC (N : ℕ) : ℕ := ⌊Jc N⌋₊
/-- `b = √ν / q`. -/
noncomputable def bC (N : ℕ) (ν : ℝ) : ℝ := Real.sqrt ν / (qC N : ℝ)
/-- `p = max (2, J^{2/3})`. -/
noncomputable def pC (N : ℕ) : ℝ := max 2 (Jc N ^ (2 / 3 : ℝ))
/-- `κ = a^{1 - 3/q}`. -/
noncomputable def kappaC (N : ℕ) (ν : ℝ) : ℝ := aC N ν ^ (1 - 3 / (qC N : ℝ))
/-- `|d| = ϑ / N` (the source's `d = ± ϑ/N`). -/
noncomputable def dC (N : ℕ) (ν : ℝ) : ℝ := thetaC N ν / N

section Exact

variable {N : ℕ} {ν : ℝ}

theorem Lc_eq (hN : 1 ≤ N) (hν : 0 < ν) : Lc N ν = 2 * Jc N / 3 + Real.log ν :=
  log_rpow_two_thirds_mul hN hν

theorem N_eq (hN : 1 ≤ N) : (N : ℝ) = Real.exp (Jc N) :=
  (Real.exp_log (by exact_mod_cast hN)).symm

theorem Hc_eq (hN : 1 ≤ N) : Hc N = Real.exp (-Jc N / 3) := rpow_neg_third_eq hN

theorem nu_eq (hN : 1 ≤ N) (hν : 0 < ν) : ν = Real.exp (Lc N ν - 2 * Jc N / 3) := by
  rw [Lc_eq hN hν]; ring_nf; rw [Real.exp_log hν]

theorem sqrt_nu_eq (hN : 1 ≤ N) (hν : 0 < ν) : Real.sqrt ν = Real.exp (Lc N ν / 2 - Jc N / 3) := by
  conv_lhs => rw [nu_eq hN hν]
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← Real.exp_add]
  congr 1; ring

theorem aC_eq (hN : 1 ≤ N) : aC N ν = Real.exp (Lc N ν / 4 - Jc N / 3) := by
  unfold aC; rw [Hc_eq hN, ← Real.exp_add]; congr 1; ring

theorem thetaC_eq (hN : 1 ≤ N) : thetaC N ν = Real.exp (Jc N / 3 - 3 * Lc N ν / 8) := by
  unfold thetaC; rw [Hc_eq hN, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring

theorem rC_eq (hN : 1 ≤ N) : rC N ν = Real.exp (7 * Lc N ν / 16 - Jc N / 3) := by
  unfold rC; rw [Hc_eq hN, ← Real.exp_add]; congr 1; ring

theorem dC_eq (hN : 1 ≤ N) : dC N ν = Real.exp (-(2 * Jc N / 3) - 3 * Lc N ν / 8) := by
  unfold dC; rw [thetaC_eq hN, N_eq hN, ← Real.exp_sub]; congr 1; ring

theorem aC_pos (hN : 1 ≤ N) : 0 < aC N ν := by rw [aC_eq hN]; exact Real.exp_pos _
theorem dC_pos (hN : 1 ≤ N) : 0 < dC N ν := by rw [dC_eq hN]; exact Real.exp_pos _
theorem rC_pos (hN : 1 ≤ N) : 0 < rC N ν := by rw [rC_eq hN]; exact Real.exp_pos _
theorem thetaC_pos (hN : 1 ≤ N) : 0 < thetaC N ν := by rw [thetaC_eq hN]; exact Real.exp_pos _

/-- `|d| a⁻² = e^{-7L/8}` for `d = ± ϑ/N` (the corresponding source passage). -/
theorem abs_d_mul_inv_sq (hN : 1 ≤ N) {d : ℝ} (hd : d = dC N ν ∨ d = -dC N ν) :
    |d| * (aC N ν ^ 2)⁻¹ = Real.exp (-(7 * Lc N ν / 8)) := by
  have : |d| = dC N ν := by
    rcases hd with h | h <;> rw [h]
    · exact abs_of_pos (dC_pos hN)
    · rw [abs_neg]; exact abs_of_pos (dC_pos hN)
  rw [this, dC_eq hN, aC_eq hN, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
  congr 1; push_cast; ring

/-- `N a³ = e^{3L/4}` (the corresponding source passage, the corresponding source passage). -/
theorem N_mul_a_cube (hN : 1 ≤ N) : (N : ℝ) * aC N ν ^ 3 = Real.exp (3 * Lc N ν / 4) := by
  rw [N_eq hN, aC_eq hN, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

/-- `ϑ r = e^{L/16}` (the corresponding source passage). -/
theorem thetaC_mul_rC (hN : 1 ≤ N) : thetaC N ν * rC N ν = Real.exp (Lc N ν / 16) := by
  rw [thetaC_eq hN, rC_eq hN, ← Real.exp_add]; congr 1; ring

/-- `a² / ν = e^{-L/2}`. -/
theorem aC_sq_div (hN : 1 ≤ N) (hν : 0 < ν) : aC N ν ^ 2 / ν = Real.exp (-(Lc N ν / 2)) := by
  have hνeq := nu_eq hN hν
  rw [aC_eq hN, ← Real.exp_nat_mul]
  generalize Lc N ν = L at hνeq ⊢
  conv_lhs => rw [hνeq]
  rw [← Real.exp_sub]; congr 1; push_cast; ring

/-- `a / √ν = e^{-L/4}`. -/
theorem aC_div_sqrt (hN : 1 ≤ N) (hν : 0 < ν) :
    aC N ν / Real.sqrt ν = Real.exp (-(Lc N ν / 4)) := by
  rw [aC_eq hN, sqrt_nu_eq hN hν, ← Real.exp_sub]; congr 1; ring

theorem qC_pos {N : ℕ} (hq : (4 : ℝ) ≤ qC N) : (0 : ℝ) < qC N := by linarith

theorem bC_eq (hN : 1 ≤ N) (hν : 0 < ν) :
    bC N ν = Real.exp (Lc N ν / 2 - Jc N / 3) / qC N := by
  unfold bC; rw [sqrt_nu_eq hN hν]

/-- `b / a = e^{L/4} / q`. -/
theorem bC_div_aC (hN : 1 ≤ N) (hν : 0 < ν) (hq : (4 : ℝ) ≤ qC N) :
    bC N ν / aC N ν = Real.exp (Lc N ν / 4) / qC N := by
  have hq0 := qC_pos hq
  have e1 : Real.exp (Lc N ν / 2 - Jc N / 3) =
      Real.exp (Lc N ν / 4) * Real.exp (Lc N ν / 4 - Jc N / 3) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [bC_eq hN hν, aC_eq hN, e1]
  field_simp

theorem exp_mul_div_exp (A B q : ℝ) : Real.exp A * q / Real.exp B = q * Real.exp (A - B) := by
  rw [Real.exp_sub]; ring

/-- `a² / b = q H` (the corresponding source passage). -/
theorem aC_sq_div_bC (hN : 1 ≤ N) (hν : 0 < ν) (hq : (4 : ℝ) ≤ qC N) :
    aC N ν ^ 2 / bC N ν = qC N * Hc N := by
  have hq0 := qC_pos hq
  rw [aC_eq hN, bC_eq hN hν, Hc_eq hN, ← Real.exp_nat_mul, div_div_eq_mul_div, exp_mul_div_exp]
  congr 2; push_cast; ring

/-- `ν / r = e^{9L/16 - J/3}` (the corresponding source passage). -/
theorem nu_div_rC (hN : 1 ≤ N) (hν : 0 < ν) :
    ν / rC N ν = Real.exp (9 * Lc N ν / 16 - Jc N / 3) := by
  have hνeq := nu_eq hN hν
  rw [rC_eq hN]
  generalize Lc N ν = L at hνeq ⊢
  conv_lhs => rw [hνeq]
  rw [← Real.exp_sub]; congr 1; ring

/-- `N d² / a = e^{-L}` (the corresponding source passage: `N d²/a ≤ ... e^{-L}`). -/
theorem N_dC_sq_div_aC (hN : 1 ≤ N) :
    (N : ℝ) * dC N ν ^ 2 / aC N ν = Real.exp (-Lc N ν) := by
  rw [N_eq hN, dC_eq hN, aC_eq hN, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub]
  congr 1; push_cast; ring

/-- `N ν d² a⁻³ = e^{-L/2}` (the corresponding source passage). -/
theorem N_nu_dC_sq_div_aC_cube (hN : 1 ≤ N) (hν : 0 < ν) :
    (N : ℝ) * ν * dC N ν ^ 2 / aC N ν ^ 3 = Real.exp (-(Lc N ν / 2)) := by
  have hνeq := nu_eq hN hν
  rw [N_eq hN, dC_eq hN, aC_eq hN, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  generalize Lc N ν = L at hνeq ⊢
  conv_lhs => rw [hνeq]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 1; push_cast; ring

/-- `N a |d| = e^{-L/8}` (the corresponding source passage). -/
theorem N_mul_aC_mul_dC (hN : 1 ≤ N) :
    (N : ℝ) * aC N ν * dC N ν = Real.exp (-(Lc N ν / 8)) := by
  rw [N_eq hN, dC_eq hN, aC_eq hN, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- `|d| b a⁻³ = q⁻¹ e^{-5L/8}` (the corresponding source passage). -/
theorem dC_mul_bC_div_aC_cube (hN : 1 ≤ N) (hν : 0 < ν) (hq : (4 : ℝ) ≤ qC N) :
    dC N ν * bC N ν / aC N ν ^ 3 = (qC N : ℝ)⁻¹ * Real.exp (-(5 * Lc N ν / 8)) := by
  have hd := abs_d_mul_inv_sq (ν := ν) hN (d := dC N ν) (Or.inl rfl)
  rw [abs_of_pos (dC_pos hN)] at hd
  have hb := bC_div_aC hN hν hq
  have ha := aC_pos (ν := ν) hN
  have hq0 := qC_pos hq
  have e : dC N ν * bC N ν / aC N ν ^ 3 =
      (dC N ν * (aC N ν ^ 2)⁻¹) * (bC N ν / aC N ν) := by field_simp
  have key : Real.exp (-(7 * Lc N ν / 8)) * Real.exp (Lc N ν / 4) =
      Real.exp (-(5 * Lc N ν / 8)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, hd, hb]
  calc Real.exp (-(7 * Lc N ν / 8)) * (Real.exp (Lc N ν / 4) / qC N)
      = (Real.exp (-(7 * Lc N ν / 8)) * Real.exp (Lc N ν / 4)) / qC N := by ring
    _ = _ := by rw [key]; ring

/-- `q a² / ν = q e^{-L/2}`. -/
theorem q_mul_aC_sq_div_nu (hN : 1 ≤ N) (hν : 0 < ν) :
    (qC N : ℝ) * aC N ν ^ 2 / ν = qC N * Real.exp (-(Lc N ν / 2)) := by
  rw [mul_div_assoc, aC_sq_div hN hν]

/-- `q b² / ν = 1/q` and `b² = ν / q²` (the corresponding source passage, the corresponding source passage). -/
theorem bC_sq (hν : 0 < ν) (hq : (4 : ℝ) ≤ qC N) : bC N ν ^ 2 = ν / (qC N : ℝ) ^ 2 := by
  unfold bC; rw [div_pow, Real.sq_sqrt hν.le]

theorem q_mul_bC_sq_div_nu (hν : 0 < ν) (hq : (4 : ℝ) ≤ qC N) :
    (qC N : ℝ) * bC N ν ^ 2 / ν = 1 / qC N := by
  have hq0 := qC_pos hq
  rw [bC_sq hν hq]; field_simp

theorem bC_sq_le (hν : 0 < ν) (hq : (4 : ℝ) ≤ qC N) : bC N ν ^ 2 ≤ ν := by
  rw [bC_sq hν hq]
  exact div_le_self hν.le (by nlinarith)

/-- `a² / r = e^{L/16 - J/3}` (so `a²/r = H e^{L/16}`; the corresponding source passage). -/
theorem aC_sq_div_rC (hN : 1 ≤ N) :
    aC N ν ^ 2 / rC N ν = Real.exp (Lc N ν / 16 - Jc N / 3) := by
  rw [aC_eq hN, rC_eq hN, ← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring

end Exact

section Asymptotics

variable {𝓕 : Filter ℕ} {J L : ℕ → ℝ}

theorem tendsto_mul_exp_neg {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hJ : Tendsto J 𝓕 atTop) (hL : ∀ᶠ N in 𝓕, c * J N ^ (1 / 3 : ℝ) ≤ L N) :
    Tendsto (fun N => J N * Real.exp (-(κ * L N))) 𝓕 (𝓝 0) := by
  have hb : 0 < κ * c := mul_pos hκ hc
  have h1 : Tendsto (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (3 : ℝ) *
      Real.exp (-(κ * c) * x ^ (1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (κ * c) hb).comp
      (tendsto_rpow_atTop (by norm_num))
  have h2 := h1.comp hJ
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [hJ.eventually_ge_atTop 0] with N hN
    positivity
  · filter_upwards [hL, hJ.eventually_ge_atTop 0] with N hN h0
    have e : (J N ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = J N := by
      rw [← Real.rpow_mul h0]; norm_num
    simp only [Function.comp, e]
    gcongr
    nlinarith

theorem tendsto_atTop_of_lower {c : ℝ} (hc : 0 < c)
    (hJ : Tendsto J 𝓕 atTop) (hL : ∀ᶠ N in 𝓕, c * J N ^ (1 / 3 : ℝ) ≤ L N) :
    Tendsto L 𝓕 atTop := by
  have h1 : Tendsto (fun N => c * J N ^ (1 / 3 : ℝ)) 𝓕 atTop :=
    Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop (by norm_num)).comp hJ)
  exact tendsto_atTop_mono' _ hL h1

theorem eventually_le_eps_mul {ε : ℝ} (hε : 0 < ε) (hJ : Tendsto J 𝓕 atTop)
    (hL : ∀ᶠ N in 𝓕, L N ≤ J N ^ (3 / 4 : ℝ)) : ∀ᶠ N in 𝓕, L N ≤ ε * J N := by
  have h1 : Tendsto (fun N => J N ^ (1 / 4 : ℝ)) 𝓕 atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hJ
  filter_upwards [hL, h1.eventually_ge_atTop (1 / ε), hJ.eventually_gt_atTop 0] with N h h1 h0
  have e : J N = J N ^ (3 / 4 : ℝ) * J N ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have hp : 0 ≤ J N ^ (3 / 4 : ℝ) := by positivity
  calc L N ≤ J N ^ (3 / 4 : ℝ) := h
    _ = ε * (J N ^ (3 / 4 : ℝ) * (1 / ε)) := by field_simp
    _ ≤ ε * (J N ^ (3 / 4 : ℝ) * J N ^ (1 / 4 : ℝ)) := by gcongr
    _ = ε * J N := by rw [← e]

/-- `J e^{-αJ + βL} → 0` when `L = o(J)` (given by `L ≤ J^{3/4}`) and `α > 0`. -/
theorem tendsto_mul_exp_J {α β : ℝ} (hα : 0 < α)
    (hJ : Tendsto J 𝓕 atTop) (hL : ∀ᶠ N in 𝓕, L N ≤ J N ^ (3 / 4 : ℝ)) (hL0 : ∀ᶠ N in 𝓕, 0 ≤ L N) :
    Tendsto (fun N => J N * Real.exp (-(α * J N) + β * L N)) 𝓕 (𝓝 0) := by
  set ε : ℝ := α / (2 * (|β| + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have h1 := eventually_le_eps_mul hεpos hJ hL
  have h2 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(α / 2) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (α / 2) (by positivity)
  have h3 := h2.comp hJ
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [hJ.eventually_ge_atTop 0] with N hN
    positivity
  · filter_upwards [h1, hL0, hJ.eventually_ge_atTop 0] with N h h0 hJ0
    simp only [Function.comp, Real.rpow_one]
    gcongr
    have : β * L N ≤ |β| * (ε * J N) :=
      calc β * L N ≤ |β| * L N := mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |β| * (ε * J N) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    have : |β| * (ε * J N) ≤ α / 2 * J N := by
      have : |β| * ε ≤ α / 2 := by
        rw [hε, mul_div_assoc']
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg β]
      nlinarith
    nlinarith

end Asymptotics


theorem tendsto_Jc : Tendsto Jc atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem kappaC_eq {N : ℕ} {ν : ℝ} (hN : 1 ≤ N) :
    kappaC N ν = aC N ν * aC N ν ^ (-3 / (qC N : ℝ)) := by
  unfold kappaC
  have : (1 : ℝ) - 3 / (qC N : ℝ) = 1 + -3 / (qC N : ℝ) := by ring
  rw [this, Real.rpow_add (aC_pos hN), Real.rpow_one]

section Main

variable {ν : ℕ → ℝ} {𝓕 : Filter ℕ}

/-- The two growth hypotheses unfolded along `𝓕`. -/
theorem growth_lower {c : ℝ} (hc : 0 < c) (h𝓕 : 𝓕 ≤ atTop)
    (hcL : ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    ∀ᶠ N in 𝓕, c * Jc N ^ (1 / 3 : ℝ) ≤ Lc N (ν N) := by
  have hJ : Tendsto Jc 𝓕 atTop := tendsto_Jc.mono_left h𝓕
  filter_upwards [Filter.Eventually.filter_mono h𝓕 hcL, hJ.eventually_gt_atTop 0] with N h h0
  have hp : 0 < Jc N ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos h0 _
  exact ((lt_div_iff₀ hp).1 h).le

/-- **`cube_parameters`, eventual part.**  Along any `𝓕 ≤ atTop` on which `L ≤ J^{3/4}` holds
eventually and under `cube:condition` (with some `c > 0`):
`0 < L ≤ J/3`, `0 < a < 1`, `a ≤ √ν`, `ν ≤ 1`, `q ≥ 4`, `q ≤ J`, `a^{-3/q} ≤ e²`, `a⁻¹ ≤ N^{1/3}`,
`κ ≤ e² a ≤ e² √ν`, `q b²/ν ≤ 1`, `b² ≤ ν`, `Γ_N = L`, `R = e^{L/100}`, `p ≥ 6`, the
`eq:ordinary` premise bound `(q/ν) κ² (1+2R)^16 ≤ e⁴ 3^16 J e^{-17L/50}` and the coefficient
bounds at the corresponding source passage (`(q/ν)κ² ≤ e⁴ J e^{-L/2}`, `κ|d|a⁻³ ≤ e² e^{-7L/8}`,
`Nκ|d| ≤ e² e^{-L/8}`, `Nν d² a^{-3-3/q} ≤ e² e^{-L/2}`). -/
theorem cube_parameters_eventually (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    ∀ᶠ N in 𝓕,
      0 < Lc N (ν N) ∧ Lc N (ν N) ≤ Jc N / 3 ∧
      0 < aC N (ν N) ∧ aC N (ν N) < 1 ∧ aC N (ν N) ≤ Real.sqrt (ν N) ∧ ν N ≤ 1 ∧
      (4 : ℝ) ≤ qC N ∧ (qC N : ℝ) ≤ Jc N ∧
      aC N (ν N) ^ (-3 / (qC N : ℝ)) ≤ Real.exp 2 ∧
      (aC N (ν N))⁻¹ ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧
      kappaC N (ν N) ≤ Real.exp 2 * aC N (ν N) ∧ kappaC N (ν N) ≤ Real.exp 2 * Real.sqrt (ν N) ∧
      (qC N : ℝ) * bC N (ν N) ^ 2 / ν N ≤ 1 ∧ bC N (ν N) ^ 2 ≤ ν N ∧
      gammaN N (ν N) = Lc N (ν N) ∧ RParam N (ν N) = Real.exp (Lc N (ν N) / 100) ∧
      (6 : ℝ) ≤ pC N ∧
      (qC N : ℝ) * kappaC N (ν N) ^ 2 * (1 + 2 * RParam N (ν N)) ^ 16 / ν N ≤
        Real.exp 4 * 3 ^ 16 * (Jc N * Real.exp (-(17 / 50 * Lc N (ν N)))) ∧
      (qC N : ℝ) / ν N * kappaC N (ν N) ^ 2 ≤
        Real.exp 4 * (Jc N * Real.exp (-(1 / 2 * Lc N (ν N)))) ∧
      kappaC N (ν N) * dC N (ν N) / aC N (ν N) ^ 3 ≤ Real.exp 2 * Real.exp (-(7 * Lc N (ν N) / 8)) ∧
      (N : ℝ) * kappaC N (ν N) * dC N (ν N) ≤ Real.exp 2 * Real.exp (-(Lc N (ν N) / 8)) ∧
      (N : ℝ) * ν N * dC N (ν N) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) ≤
        Real.exp 2 * Real.exp (-(Lc N (ν N) / 2)) := by
  obtain ⟨c, hc, hcL⟩ := hcond
  have hJ : Tendsto Jc 𝓕 atTop := tendsto_Jc.mono_left h𝓕
  have hlow := growth_lower hc h𝓕 hcL
  have hthird := eventually_le_eps_mul (show (0 : ℝ) < 1 / 3 by norm_num) hJ hL
  have hp6 : ∀ᶠ N in 𝓕, (6 : ℝ) ≤ Jc N ^ (2 / 3 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hJ).eventually_ge_atTop 6
  filter_upwards [hlow, hthird, hp6, hJ.eventually_ge_atTop 4,
    Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N hl ht hp hJ4 hN1
  set L := Lc N (ν N) with hLdef
  set J := Jc N with hJdef
  have hν := hpos N hN1
  have hJp : 0 < J := by linarith
  have hLpos : 0 < L := by
    have : 0 < c * J ^ (1 / 3 : ℝ) := mul_pos hc (Real.rpow_pos_of_pos hJp _)
    linarith
  have hL3 : L ≤ J / 3 := by linarith
  have ha := aC_pos (ν := ν N) hN1
  have haexp := aC_eq (ν := ν N) hN1
  rw [← hLdef, ← hJdef] at haexp
  -- q bounds
  have hq4 : (4 : ℝ) ≤ qC N := by
    unfold qC; exact_mod_cast Nat.le_floor (by exact_mod_cast hJ4)
  have hqJ : (qC N : ℝ) ≤ J := Nat.floor_le hJp.le
  have hJq : J ≤ 2 * qC N := by
    have : J < (qC N : ℝ) + 1 := Nat.lt_floor_add_one J
    linarith
  have hq0 : (0 : ℝ) < qC N := by linarith
  have ha1 : aC N (ν N) < 1 := by
    rw [haexp]; calc Real.exp (L / 4 - J / 3) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have hasq : aC N (ν N) ≤ Real.sqrt (ν N) := by
    have := aC_div_sqrt hN1 hν
    have hs : 0 < Real.sqrt (ν N) := Real.sqrt_pos.2 hν
    rw [div_eq_iff hs.ne'] at this
    rw [this]
    have : Real.exp (-(L / 4)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
    nlinarith
  have hν1 : ν N ≤ 1 := by
    calc ν N = Real.exp (L - 2 * J / 3) := nu_eq hN1 hν
      _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have hw : aC N (ν N) ^ (-3 / (qC N : ℝ)) ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos ha, haexp, Real.log_exp]
    refine Real.exp_le_exp.2 ?_
    have e : (L / 4 - J / 3) * (-3 / (qC N : ℝ)) = (J - 3 * L / 4) / qC N := by
      field_simp; ring
    rw [e, div_le_iff₀ hq0]; linarith
  have hw0 : 0 ≤ aC N (ν N) ^ (-3 / (qC N : ℝ)) := Real.rpow_nonneg ha.le _
  have hainv : (aC N (ν N))⁻¹ ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    rw [haexp, ← Real.exp_neg, Real.rpow_def_of_pos (by exact_mod_cast hN1 : (0 : ℝ) < N)]
    refine Real.exp_le_exp.2 ?_
    show -(L / 4 - J / 3) ≤ J * (1 / 3)
    linarith
  have hκ := kappaC_eq (ν := ν N) hN1
  have hk1 : kappaC N (ν N) ≤ Real.exp 2 * aC N (ν N) := by
    rw [hκ]
    calc aC N (ν N) * aC N (ν N) ^ (-3 / (qC N : ℝ)) ≤ aC N (ν N) * Real.exp 2 := by gcongr
      _ = _ := mul_comm _ _
  have hk2 := hk1.trans (mul_le_mul_of_nonneg_left hasq (Real.exp_pos 2).le)
  have hqb : (qC N : ℝ) * bC N (ν N) ^ 2 / ν N ≤ 1 := by
    rw [q_mul_bC_sq_div_nu hν hq4, div_le_one hq0]; linarith
  have hΓ : gammaN N (ν N) = L := by
    have h : L = 2 * J / 3 + Real.log (ν N) := Lc_eq hN1 hν
    unfold gammaN
    rw [one_div, Real.log_inv]
    exact min_eq_right (show L ≤ -Real.log (ν N) by linarith)
  have hR : RParam N (ν N) = Real.exp (L / 100) := by unfold RParam; rw [hΓ]
  have hp6' : (6 : ℝ) ≤ pC N := hp.trans (le_max_right _ _)
  -- the coefficient bounds
  have hk2sq : kappaC N (ν N) ^ 2 ≤ Real.exp 4 * aC N (ν N) ^ 2 := by
    rw [hκ, mul_pow]
    have : (aC N (ν N) ^ (-3 / (qC N : ℝ))) ^ 2 ≤ Real.exp 4 := by
      calc (aC N (ν N) ^ (-3 / (qC N : ℝ))) ^ 2 ≤ Real.exp 2 ^ 2 := by gcongr
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    calc aC N (ν N) ^ 2 * (aC N (ν N) ^ (-3 / (qC N : ℝ))) ^ 2 ≤ aC N (ν N) ^ 2 * Real.exp 4 := by
          gcongr
      _ = _ := mul_comm _ _
  have hq_aa : (qC N : ℝ) * aC N (ν N) ^ 2 / ν N = qC N * Real.exp (-(L / 2)) :=
    q_mul_aC_sq_div_nu hN1 hν
  have hc1 : (qC N : ℝ) / ν N * kappaC N (ν N) ^ 2 ≤
      Real.exp 4 * (J * Real.exp (-(1 / 2 * L))) := by
    calc (qC N : ℝ) / ν N * kappaC N (ν N) ^ 2
        ≤ (qC N : ℝ) / ν N * (Real.exp 4 * aC N (ν N) ^ 2) := by gcongr
      _ = Real.exp 4 * ((qC N : ℝ) * aC N (ν N) ^ 2 / ν N) := by ring
      _ = Real.exp 4 * (qC N * Real.exp (-(1 / 2 * L))) := by rw [hq_aa]; congr 3; ring
      _ ≤ _ := by gcongr
  have hR1 : 1 ≤ RParam N (ν N) := by rw [hR]; exact Real.one_le_exp (by linarith)
  have hord : (qC N : ℝ) * kappaC N (ν N) ^ 2 * (1 + 2 * RParam N (ν N)) ^ 16 / ν N ≤
      Real.exp 4 * 3 ^ 16 * (J * Real.exp (-(17 / 50 * L))) := by
    have h16 : (1 + 2 * RParam N (ν N)) ^ 16 ≤ 3 ^ 16 * Real.exp (16 / 100 * L) := by
      calc (1 + 2 * RParam N (ν N)) ^ 16 ≤ (3 * RParam N (ν N)) ^ 16 :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 3 ^ 16 * Real.exp (16 / 100 * L) := by
            rw [mul_pow, hR, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    calc (qC N : ℝ) * kappaC N (ν N) ^ 2 * (1 + 2 * RParam N (ν N)) ^ 16 / ν N
        ≤ (qC N : ℝ) * (Real.exp 4 * aC N (ν N) ^ 2) * (3 ^ 16 * Real.exp (16 / 100 * L)) / ν N := by
          gcongr
      _ = Real.exp 4 * 3 ^ 16 * (((qC N : ℝ) * aC N (ν N) ^ 2 / ν N) * Real.exp (16 / 100 * L)) := by
          ring
      _ = Real.exp 4 * 3 ^ 16 * (qC N * Real.exp (-(17 / 50 * L))) := by
          have e : Real.exp (-(L / 2)) * Real.exp (16 / 100 * L) = Real.exp (-(17 / 50 * L)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hq_aa, mul_assoc (qC N : ℝ), e]
      _ ≤ _ := by gcongr
  have hd := abs_d_mul_inv_sq (ν := ν N) hN1 (d := dC N (ν N)) (Or.inl rfl)
  rw [abs_of_pos (dC_pos hN1)] at hd
  have hkd : kappaC N (ν N) * dC N (ν N) / aC N (ν N) ^ 3 ≤
      Real.exp 2 * Real.exp (-(7 * L / 8)) := by
    have : kappaC N (ν N) * dC N (ν N) / aC N (ν N) ^ 3 =
        aC N (ν N) ^ (-3 / (qC N : ℝ)) * (dC N (ν N) * (aC N (ν N) ^ 2)⁻¹) := by
      rw [hκ]; field_simp
    rw [this, hd]; gcongr
  have hNkd : (N : ℝ) * kappaC N (ν N) * dC N (ν N) ≤ Real.exp 2 * Real.exp (-(L / 8)) := by
    have : (N : ℝ) * kappaC N (ν N) * dC N (ν N) =
        aC N (ν N) ^ (-3 / (qC N : ℝ)) * ((N : ℝ) * aC N (ν N) * dC N (ν N)) := by
      rw [hκ]; ring
    rw [this, N_mul_aC_mul_dC hN1]; gcongr
  have hNnd : (N : ℝ) * ν N * dC N (ν N) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) ≤
      Real.exp 2 * Real.exp (-(L / 2)) := by
    have e3 : aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) =
        (aC N (ν N) ^ 3)⁻¹ * aC N (ν N) ^ (-3 / (qC N : ℝ)) := by
      have h1 : (-3 - 3 / (qC N : ℝ)) = (-3 : ℝ) + -3 / (qC N : ℝ) := by ring
      have h3 : aC N (ν N) ^ (-3 : ℝ) = (aC N (ν N) ^ 3)⁻¹ := by
        rw [Real.rpow_neg ha.le]; congr 1; exact_mod_cast Real.rpow_natCast (aC N (ν N)) 3
      rw [h1, Real.rpow_add ha, h3]
    have : (N : ℝ) * ν N * dC N (ν N) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) =
        aC N (ν N) ^ (-3 / (qC N : ℝ)) * ((N : ℝ) * ν N * dC N (ν N) ^ 2 / aC N (ν N) ^ 3) := by
      rw [e3]; ring
    rw [this, N_nu_dC_sq_div_aC_cube hN1 hν]; gcongr
  exact ⟨hLpos, hL3, ha, ha1, hasq, hν1, hq4, hqJ, hw, hainv, hk1, hk2, hqb,
    bC_sq_le hν hq4, hΓ, hR, hp6', hord, hc1, hkd, hNkd, hNnd⟩

/-- **`cube_parameters`, limit part** (same hypotheses as `cube_parameters_eventually`). -/
theorem cube_parameters_limits (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    Tendsto (fun N => Lc N (ν N)) 𝓕 atTop ∧
    Tendsto (fun N => Lc N (ν N) / Jc N) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => (qC N : ℝ) * kappaC N (ν N) ^ 2 * (1 + 2 * RParam N (ν N)) ^ 16 / ν N)
      𝓕 (𝓝 0) ∧
    Tendsto (fun N => RParam N (ν N) / ((N : ℝ) * aC N (ν N) ^ 3)) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => thetaC N (ν N) * rC N (ν N) / Jc N) 𝓕 atTop ∧
    Tendsto (fun N => RParam N (ν N) / (thetaC N (ν N) * rC N (ν N))) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => ν N * Jc N / rC N (ν N)) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => ν N * Real.log (2 / aC N (ν N)) / rC N (ν N)) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => pC N * aC N (ν N) ^ 2 / rC N (ν N)) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => Jc N * Real.exp (-(1 / 2 * Lc N (ν N)))) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => Real.exp (-(7 * Lc N (ν N) / 8))) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => (qC N : ℝ)⁻¹ * Real.exp (-(5 * Lc N (ν N) / 8))) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => Jc N * Real.exp (-(1 / 8 * Lc N (ν N)))) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => aC N (ν N) ^ 2 / bC N (ν N)) 𝓕 (𝓝 0) := by
  obtain ⟨c, hc, hcL⟩ := hcond
  have hJ : Tendsto Jc 𝓕 atTop := tendsto_Jc.mono_left h𝓕
  have hlow := growth_lower hc h𝓕 hcL
  have hev := cube_parameters_eventually hpos h𝓕 hL ⟨c, hc, hcL⟩
  have hLtop : Tendsto (fun N => Lc N (ν N)) 𝓕 atTop := tendsto_atTop_of_lower hc hJ hlow
  have hJ1 : ∀ᶠ N in 𝓕, 1 ≤ Jc N := hJ.eventually_ge_atTop 1
  have hN1 : ∀ᶠ N in 𝓕, 1 ≤ N := Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)
  have hmul : ∀ {κ : ℝ}, 0 < κ →
      Tendsto (fun N => Jc N * Real.exp (-(κ * Lc N (ν N)))) 𝓕 (𝓝 0) :=
    fun hκ => tendsto_mul_exp_neg hc hκ hJ hlow
  have hexp : ∀ {κ : ℝ}, 0 < κ → Tendsto (fun N => Real.exp (-(κ * Lc N (ν N)))) 𝓕 (𝓝 0) := by
    intro κ hκ
    refine squeeze_zero' ?_ ?_ (hmul hκ)
    · exact Eventually.of_forall fun N => (Real.exp_pos _).le
    · filter_upwards [hJ1] with N h
      have := Real.exp_pos (-(κ * Lc N (ν N)))
      nlinarith
  have hmulJ : ∀ {α β : ℝ}, 0 < α →
      Tendsto (fun N => Jc N * Real.exp (-(α * Jc N) + β * Lc N (ν N))) 𝓕 (𝓝 0) := by
    intro α β hα
    refine tendsto_mul_exp_J hα hJ hL ?_
    filter_upwards [hev] with N h using h.1.le
  refine ⟨hLtop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmul (by norm_num), ?_, ?_, hmul (by norm_num), ?_⟩
  · -- L / J → 0
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [hev, hJ1] with N h hJ'
      exact lt_of_lt_of_le ha (div_nonneg h.1.le (by linarith))
    · have := eventually_le_eps_mul (half_pos ha) hJ hL
      filter_upwards [this, hJ1] with N h hJ'
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
  · -- (q/ν) κ² (1+2R)^16 → 0
    have h1 := (hmul (show (0 : ℝ) < 17 / 50 by norm_num)).const_mul (Real.exp 4 * 3 ^ 16)
    rw [mul_zero] at h1
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hev, hN1] with N h hN
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -⟩ := h
      exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (pow_nonneg (by rw [hR]; positivity) _)) (hpos N hN).le
    · filter_upwards [hev] with N h
      exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · -- R / (N a³) → 0
    refine (hexp (κ := 37 / 50) (by norm_num)).congr' ?_
    filter_upwards [hev, hN1] with N h hN
    rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, N_mul_a_cube hN, ← Real.exp_sub]
    congr 1; ring
  · -- ϑ r / J → ∞
    have h1 := hmul (show (0 : ℝ) < 1 / 16 by norm_num)
    have h2 : Tendsto (fun N => Jc N * Real.exp (-(1 / 16 * Lc N (ν N)))) 𝓕 (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
      filter_upwards [hJ.eventually_gt_atTop 0] with N h
      exact mul_pos h (Real.exp_pos _)
    refine (tendsto_inv_nhdsGT_zero.comp h2).congr' ?_
    filter_upwards [hJ.eventually_gt_atTop 0, hN1] with N h hN
    simp only [Function.comp]
    have e : Real.exp (1 / 16 * Lc N (ν N)) = Real.exp (Lc N (ν N) / 16) := by congr 1; ring
    rw [thetaC_mul_rC hN, mul_inv, ← Real.exp_neg, neg_neg, e]; ring
  · -- R / (ϑ r) → 0
    refine (hexp (κ := 21 / 400) (by norm_num)).congr' ?_
    filter_upwards [hev, hN1] with N h hN
    rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, thetaC_mul_rC hN, ← Real.exp_sub]
    congr 1; ring
  · -- ν J / r → 0
    refine (hmulJ (α := 1 / 3) (β := 9 / 16) (by norm_num)).congr' ?_
    filter_upwards [hN1] with N hN
    have hν := hpos N hN
    rw [show ν N * Jc N / rC N (ν N) = Jc N * (ν N / rC N (ν N)) by ring, nu_div_rC hN hν]
    congr 2; ring
  · -- ν log(2/a) / r → 0
    have h7 : Tendsto (fun N => ν N * Jc N / rC N (ν N)) 𝓕 (𝓝 0) := by
      refine (hmulJ (α := 1 / 3) (β := 9 / 16) (by norm_num)).congr' ?_
      filter_upwards [hN1] with N hN
      have hν := hpos N hN
      rw [show ν N * Jc N / rC N (ν N) = Jc N * (ν N / rC N (ν N)) by ring, nu_div_rC hN hν]
      congr 2; ring
    refine squeeze_zero' ?_ ?_ h7
    · filter_upwards [hev, hN1] with N h hN
      have hr := rC_pos (ν := ν N) hN
      have ha1 := h.2.2.2.1
      have ha := h.2.2.1
      have : 0 ≤ Real.log (2 / aC N (ν N)) :=
        Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
      exact div_nonneg (mul_nonneg (hpos N hN).le this) hr.le
    · filter_upwards [hev, hN1] with N h hN
      obtain ⟨hLpos, hL3, ha, ha1, -, -, hq4, hqJ, -⟩ := h
      have hν := hpos N hN
      have hr := rC_pos (ν := ν N) hN
      have haexp := aC_eq (ν := ν N) hN
      have hlog : Real.log (2 / aC N (ν N)) ≤ Jc N := by
        rw [Real.log_div (by norm_num) ha.ne', haexp, Real.log_exp]
        have := Real.log_two_lt_d9
        show Real.log 2 - (Lc N (ν N) / 4 - Jc N / 3) ≤ Jc N
        linarith
      gcongr
  · -- p a² / r → 0
    refine squeeze_zero' ?_ ?_ (hmulJ (α := 1 / 3) (β := 1 / 16) (by norm_num))
    · filter_upwards [hN1] with N hN
      have hr := rC_pos (ν := ν N) hN
      have : 0 ≤ pC N := le_trans (by norm_num) (le_max_left _ _)
      positivity
    · filter_upwards [hev, hN1] with N h hN
      obtain ⟨hLpos, hL3, ha, ha1, -, -, hq4, hqJ, -⟩ := h
      have hJ4 : (4 : ℝ) ≤ Jc N := by linarith
      have hp : pC N ≤ Jc N := by
        refine max_le (by linarith) ?_
        calc Jc N ^ (2 / 3 : ℝ) ≤ Jc N ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = Jc N := Real.rpow_one _
      rw [mul_div_assoc, aC_sq_div_rC hN]
      have : Real.exp (Lc N (ν N) / 16 - Jc N / 3) =
          Real.exp (-(1 / 3 * Jc N) + 1 / 16 * Lc N (ν N)) := by congr 1; ring
      rw [this]; gcongr
  · -- e^{-7L/8} → 0
    refine (hexp (κ := 7 / 8) (by norm_num)).congr (fun N => ?_)
    congr 1; ring
  · -- q⁻¹ e^{-5L/8} → 0
    refine squeeze_zero' ?_ ?_ (hexp (κ := 5 / 8) (by norm_num))
    · filter_upwards [hev] with N h
      have : (0 : ℝ) ≤ qC N := Nat.cast_nonneg _
      positivity
    · filter_upwards [hev] with N h
      have hq4 := h.2.2.2.2.2.2.1
      have : Real.exp (-(5 * Lc N (ν N) / 8)) = Real.exp (-(5 / 8 * Lc N (ν N))) := by
        congr 1; ring
      rw [this]
      have : (qC N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have := Real.exp_pos (-(5 / 8 * Lc N (ν N)))
      nlinarith
  · -- a² / b → 0
    refine squeeze_zero' ?_ ?_ (hmulJ (α := 1 / 3) (β := 0) (by norm_num))
    · filter_upwards [hev, hN1] with N h hN
      have ha := h.2.2.1
      have hb : 0 ≤ bC N (ν N) := by
        unfold bC; positivity
      positivity
    · filter_upwards [hev, hN1] with N h hN
      obtain ⟨hLpos, hL3, ha, ha1, -, -, hq4, hqJ, -⟩ := h
      rw [aC_sq_div_bC hN (hpos N hN) hq4, Hc_eq hN]
      have : Real.exp (-Jc N / 3) = Real.exp (-(1 / 3 * Jc N) + 0 * Lc N (ν N)) := by
        congr 1; ring
      rw [this]; gcongr

/-- The discharge at the corresponding source passage: with `C_v ≥ 0` and the threshold `C_T' = 16 (8 + C_v)`,
`q exp (-L/16 + (7 + C_v) J^{1/3}) → 0` along `𝓕`.  (The first term of the clipped-argument
estimate divided by `b` is at most `C_T` times this quantity; the source's `C_T' = 16(8+C_v)`.) -/
theorem cube_amplification_small (h𝓕 : 𝓕 ≤ atTop) {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hcond : ∃ c, 16 * (8 + Cv) < c ∧
      ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    Tendsto (fun N => (qC N : ℝ) *
      Real.exp (-(Lc N (ν N) / 16) + (7 + Cv) * Jc N ^ (1 / 3 : ℝ))) 𝓕 (𝓝 0) := by
  obtain ⟨c, hc, hcL⟩ := hcond
  have hc0 : 0 < c := by nlinarith
  have hJ : Tendsto Jc 𝓕 atTop := tendsto_Jc.mono_left h𝓕
  have hlow := growth_lower hc0 h𝓕 hcL
  have hJ' : Tendsto (fun N => Jc N ^ (1 / 3 : ℝ)) 𝓕 atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hJ
  have h1 := tendsto_mul_exp_neg (J := Jc) (L := fun N => Jc N ^ (1 / 3 : ℝ)) (c := 1) (κ := 1)
    one_pos one_pos hJ (Eventually.of_forall fun N => by simp)
  refine squeeze_zero' ?_ ?_ h1
  · exact Eventually.of_forall fun N => by positivity
  · filter_upwards [hlow, hJ.eventually_gt_atTop 4,
      Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N hl hJ4 hN1
    have hJp : 0 < Jc N := by linarith
    have hqJ : (qC N : ℝ) ≤ Jc N := Nat.floor_le hJp.le
    have hp : 0 ≤ Jc N ^ (1 / 3 : ℝ) := Real.rpow_nonneg hJp.le _
    have hexp : -(Lc N (ν N) / 16) + (7 + Cv) * Jc N ^ (1 / 3 : ℝ) ≤ -(1 * Jc N ^ (1 / 3 : ℝ)) := by
      nlinarith
    calc (qC N : ℝ) * Real.exp (-(Lc N (ν N) / 16) + (7 + Cv) * Jc N ^ (1 / 3 : ℝ))
        ≤ Jc N * Real.exp (-(1 * Jc N ^ (1 / 3 : ℝ))) := by
          gcongr
      _ = _ := rfl

end Main

/-- **`cube_parameters`** (supporting estimate; `SOURCE_CONCLUSION`): the scale identities are the exact
theorems above (`abs_d_mul_inv_sq`: `|d| a⁻² = e^{-7L/8}`; `N_mul_a_cube`: `N a³ = e^{3L/4}`;
`thetaC_mul_rC`: `ϑ r = e^{L/16}`; `aC_sq_div_bC`: `a²/b = qH`; `dC_mul_bC_div_aC_cube`:
`|d| b a⁻³ = q⁻¹ e^{-5L/8}`), valid for all `N ≥ 1`, `ν > 0`.  The eventual statements and
limits (`0<a<1`, `q ≥ 4`, `a^{-3/q}` bounded, `q b²/ν ≤ 1`, `b² ≤ ν`, `κ ≤ C a ≤ C √ν`,
`(q/ν)κ²(1+2R)^16 → 0`, `R = o(N a³)`, `ϑ r ≫ J`, `Γ_N = L`, `L = o(J)`, ...) hold along every
`𝓕 ≤ atTop` with `L ≤ J^{3/4}` eventually, under `cube:condition` with some `c > 0`. -/
theorem cube_parameters {ν : ℕ → ℝ} {𝓕 : Filter ℕ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (h𝓕 : 𝓕 ≤ atTop) (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    (∀ᶠ N in 𝓕,
      0 < Lc N (ν N) ∧ Lc N (ν N) ≤ Jc N / 3 ∧
      0 < aC N (ν N) ∧ aC N (ν N) < 1 ∧ aC N (ν N) ≤ Real.sqrt (ν N) ∧ ν N ≤ 1 ∧
      (4 : ℝ) ≤ qC N ∧ (qC N : ℝ) ≤ Jc N ∧
      aC N (ν N) ^ (-3 / (qC N : ℝ)) ≤ Real.exp 2 ∧
      (aC N (ν N))⁻¹ ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧
      kappaC N (ν N) ≤ Real.exp 2 * aC N (ν N) ∧ kappaC N (ν N) ≤ Real.exp 2 * Real.sqrt (ν N) ∧
      (qC N : ℝ) * bC N (ν N) ^ 2 / ν N ≤ 1 ∧ bC N (ν N) ^ 2 ≤ ν N ∧
      gammaN N (ν N) = Lc N (ν N) ∧ RParam N (ν N) = Real.exp (Lc N (ν N) / 100) ∧
      (6 : ℝ) ≤ pC N ∧
      (qC N : ℝ) * kappaC N (ν N) ^ 2 * (1 + 2 * RParam N (ν N)) ^ 16 / ν N ≤
        Real.exp 4 * 3 ^ 16 * (Jc N * Real.exp (-(17 / 50 * Lc N (ν N)))) ∧
      (qC N : ℝ) / ν N * kappaC N (ν N) ^ 2 ≤
        Real.exp 4 * (Jc N * Real.exp (-(1 / 2 * Lc N (ν N)))) ∧
      kappaC N (ν N) * dC N (ν N) / aC N (ν N) ^ 3 ≤
        Real.exp 2 * Real.exp (-(7 * Lc N (ν N) / 8)) ∧
      (N : ℝ) * kappaC N (ν N) * dC N (ν N) ≤ Real.exp 2 * Real.exp (-(Lc N (ν N) / 8)) ∧
      (N : ℝ) * ν N * dC N (ν N) ^ 2 * aC N (ν N) ^ (-3 - 3 / (qC N : ℝ)) ≤
        Real.exp 2 * Real.exp (-(Lc N (ν N) / 2))) ∧
    (Tendsto (fun N => Lc N (ν N)) 𝓕 atTop ∧
    Tendsto (fun N => Lc N (ν N) / Jc N) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => (qC N : ℝ) * kappaC N (ν N) ^ 2 * (1 + 2 * RParam N (ν N)) ^ 16 / ν N)
      𝓕 (𝓝 0) ∧
    Tendsto (fun N => RParam N (ν N) / ((N : ℝ) * aC N (ν N) ^ 3)) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => thetaC N (ν N) * rC N (ν N) / Jc N) 𝓕 atTop ∧
    Tendsto (fun N => RParam N (ν N) / (thetaC N (ν N) * rC N (ν N))) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => ν N * Jc N / rC N (ν N)) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => ν N * Real.log (2 / aC N (ν N)) / rC N (ν N)) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => pC N * aC N (ν N) ^ 2 / rC N (ν N)) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => Jc N * Real.exp (-(1 / 2 * Lc N (ν N)))) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => Real.exp (-(7 * Lc N (ν N) / 8))) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => (qC N : ℝ)⁻¹ * Real.exp (-(5 * Lc N (ν N) / 8))) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => Jc N * Real.exp (-(1 / 8 * Lc N (ν N)))) 𝓕 (𝓝 0) ∧
    Tendsto (fun N => aC N (ν N) ^ 2 / bC N (ν N)) 𝓕 (𝓝 0)) :=
  ⟨cube_parameters_eventually hpos h𝓕 hL hcond, cube_parameters_limits hpos h𝓕 hL hcond⟩

/-- The "remaining indices" `{N | L ≤ (log N)^{3/4}}` of the source (the corresponding source passage) as the index filter. -/
noncomputable def remainingIndices (ν : ℕ → ℝ) : Filter ℕ :=
  atTop ⊓ 𝓟 {N : ℕ | Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)}

theorem remainingIndices_le (ν : ℕ → ℝ) : remainingIndices ν ≤ atTop := inf_le_left

theorem remainingIndices_eventually (ν : ℕ → ℝ) :
    ∀ᶠ N in remainingIndices ν, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ) :=
  Filter.eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)

/-- `cube_parameters` along the remaining indices, with the `cube:condition` hypothesis in
exactly the form of the frozen `thm_cube`: `∃ c, C_T' < c ∧ ∀ᶠ N, c < log(N^{2/3} ν_N)/(log N)^{1/3}`
for a threshold `C_T' ≥ 0`. -/
theorem cube_parameters_remaining {ν : ℕ → ℝ} (hpos : ∀ N, 1 ≤ N → 0 < ν N) {C : ℝ} (hC : 0 ≤ C)
    (hcond : ∃ c, C < c ∧ ∀ᶠ N : ℕ in atTop,
      c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) :
    Tendsto (fun N => Lc N (ν N)) (remainingIndices ν) atTop ∧
    Tendsto (fun N => Lc N (ν N) / Jc N) (remainingIndices ν) (𝓝 0) ∧
    Tendsto (fun N => (qC N : ℝ) * kappaC N (ν N) ^ 2 * (1 + 2 * RParam N (ν N)) ^ 16 / ν N)
      (remainingIndices ν) (𝓝 0) ∧
    ∀ᶠ N in remainingIndices ν, 0 < aC N (ν N) ∧ aC N (ν N) < 1 ∧ (4 : ℝ) ≤ qC N ∧
      (qC N : ℝ) * bC N (ν N) ^ 2 / ν N ≤ 1 ∧ bC N (ν N) ^ 2 ≤ ν N ∧
      gammaN N (ν N) = Lc N (ν N) := by
  obtain ⟨c, hc, h⟩ := hcond
  have hcond' : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ) :=
    ⟨c, lt_of_le_of_lt hC hc, h⟩
  have := cube_parameters hpos (remainingIndices_le ν) (remainingIndices_eventually ν) hcond'
  refine ⟨this.2.1, this.2.2.1, this.2.2.2.1, ?_⟩
  filter_upwards [this.1] with N h
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end TerminalFieldCoulomb.Cube





