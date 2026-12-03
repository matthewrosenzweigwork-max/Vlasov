import Mathlib
import TerminalFieldCoulomb.Prep.Parameters

/-!
# Helper facts on the parameters (advisory A8)

* `gammaN_nonneg`: `Γ_N ≥ 0` when `ν ≤ 1` and `N^{2/3} ν ≥ 1`.
* `tendsto_gammaN_atTop`: `Γ_N → ∞` for `ν_N → 0` under the frozen window condition
  `log(N^{2/3} ν_N) / √(log N) > c` eventually (any `c > 0`).
* `nu_le_exp_neg_gammaN`: `ν ≤ e^{-Γ_N}`.
* `aParam_le_sqrt`: `a ≤ √ν` when `Γ_N ≥ 0`.
* `eventually_bParam_sq_le`: `b(T)² ≤ ν` eventually (the corresponding source passage), from the first budget limit of the
  reviewed `prep_parameters`.
-/

namespace TerminalFieldCoulomb.Prep

open Filter Topology

variable {N : ℕ} {ν : ℝ}

theorem gammaN_nonneg (hν1 : ν ≤ 1) (hν : 0 < ν) (hN : 1 ≤ (N : ℝ) ^ (2 / 3 : ℝ) * ν) :
    0 ≤ gammaN N ν := by
  unfold gammaN
  refine le_min (Real.log_nonneg ?_) (Real.log_nonneg hN)
  rw [le_div_iff₀ hν, one_mul]; exact hν1

theorem nu_le_exp_neg_gammaN (hν : 0 < ν) : ν ≤ Real.exp (-gammaN N ν) := by
  have h : gammaN N ν ≤ Real.log (1 / ν) := min_le_left _ _
  calc ν = Real.exp (-Real.log (1 / ν)) := by
        rw [one_div, Real.log_inv, neg_neg, Real.exp_log hν]
    _ ≤ Real.exp (-gammaN N ν) := Real.exp_le_exp.2 (by linarith)

theorem aParam_le_sqrt (hN : 1 ≤ N) (hν : 0 < ν) (hΓ : 0 ≤ gammaN N ν) :
    aParam N ν ≤ Real.sqrt ν := by
  have h1 := aParam_sq_div hN hν
  have h2 : aParam N ν ^ 2 ≤ ν := by
    have : aParam N ν ^ 2 / ν ≤ 1 := by
      rw [h1]; exact Real.exp_le_one_iff.2 (by linarith)
    rwa [div_le_one hν] at this
  rw [← Real.sqrt_sq (aParam_pos hN hν).le]
  exact Real.sqrt_le_sqrt h2

/-- `Γ_N → ∞` under `ν_N → 0` and the window condition of the frozen roots. -/
theorem tendsto_gammaN_atTop {ν : ℕ → ℝ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (hν0 : Tendsto ν atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hwin : ∀ᶠ N : ℕ in atTop,
      c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.sqrt (Real.log N)) :
    Tendsto (fun N => gammaN N (ν N)) atTop atTop := by
  -- first part: `log (1/ν) → ∞`
  have h1 : Tendsto (fun N => Real.log (1 / ν N)) atTop atTop := by
    have hinv : Tendsto (fun N => (ν N)⁻¹) atTop atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hν0, ?_⟩)
      filter_upwards [eventually_ge_atTop 1] with N hN using hpos N hN
    simp_rw [one_div]
    exact Real.tendsto_log_atTop.comp hinv
  -- second part: `log (N^{2/3} ν) ≥ c √(log N) → ∞`
  have hsq : Tendsto (fun N : ℕ => c * Real.sqrt (Real.log N)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul_atTop hc
  have h2 : Tendsto (fun N : ℕ => Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hsq
    filter_upwards [hwin, eventually_ge_atTop 3] with N hN h3
    have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hs : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.2 hlog
    rw [lt_div_iff₀ hs] at hN
    exact hN.le
  exact Filter.tendsto_inf_atTop _ h1 h2

/-- `b(T)² ≤ ν` eventually (the corresponding source passage). -/
theorem eventually_bParam_sq_le (A T : ℝ) {ν : ℕ → ℝ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (hlim : Tendsto (fun N : ℕ => (qParam N (ν N) : ℝ) * bParam A N (ν N) T ^ 2 / ν N)
      atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, bParam A N (ν N) T ^ 2 ≤ ν N := by
  filter_upwards [hlim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with N hN h1
  have hνN := hpos N h1
  have hq : (4 : ℝ) ≤ qParam N (ν N) := by
    unfold qParam; exact_mod_cast le_max_left _ _
  rw [div_lt_one hνN] at hN
  have hb : 0 ≤ bParam A N (ν N) T ^ 2 := sq_nonneg _
  nlinarith

end TerminalFieldCoulomb.Prep
