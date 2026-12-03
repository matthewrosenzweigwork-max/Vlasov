import Mathlib
import TerminalFieldCoulomb.Cube.Parameters

/-!
# Consumer corollaries of `cube_parameters` (advisory A12)

* `N a³ / J → ∞` (manuscript the corresponding source passage);
* `ϑ r - 16 R - k J → ∞` for every `k` (the corresponding source passage);
* `a^{-3/p} ≤ e^{J/p}`, `r / b = q e^{-L/16}`, and `7 J/p + C_v √p = (7 + C_v) J^{1/3}` eventually
  (the corresponding source passage).
-/

namespace TerminalFieldCoulomb.Cube

open Filter Topology
open TerminalFieldCoulomb.Prep

section

variable {ν : ℕ → ℝ} {𝓕 : Filter ℕ}

/-- `N a³ / J → ∞` (the corresponding source passage). -/
theorem N_mul_a_cube_div_J_tendsto (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    Tendsto (fun N : ℕ => (N : ℝ) * aC N (ν N) ^ 3 / Jc N) 𝓕 atTop := by
  obtain ⟨c, hc, hcL⟩ := hcond
  have hJ : Tendsto Jc 𝓕 atTop := tendsto_Jc.mono_left h𝓕
  have hlow := growth_lower hc h𝓕 hcL
  have h0 := tendsto_mul_exp_neg (κ := 3 / 4) hc (by norm_num) hJ hlow
  have hpos' : ∀ᶠ N in 𝓕, 0 < Jc N * Real.exp (-(3 / 4 * Lc N (ν N))) := by
    filter_upwards [hJ.eventually_gt_atTop 0] with N h
    positivity
  have h1 : Tendsto (fun N => Jc N * Real.exp (-(3 / 4 * Lc N (ν N)))) 𝓕 (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, hpos'⟩
  refine (tendsto_inv_nhdsGT_zero.comp h1).congr' ?_
  filter_upwards [Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N hN
  simp only [Function.comp]
  rw [N_mul_a_cube hN, mul_inv, ← Real.exp_neg, neg_neg,
    show 3 / 4 * Lc N (ν N) = 3 * Lc N (ν N) / 4 by ring]
  ring

theorem tendsto_exp_sub_poly (k : ℝ) (hk : 0 ≤ k) :
    Tendsto (fun x : ℝ => Real.exp (x / 16) - 16 * Real.exp (x / 100) - k * x ^ 3) atTop atTop := by
  have e1 : Tendsto (fun x : ℝ => Real.exp (-((21 / 400) * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
  have e2 : Tendsto (fun x : ℝ => x ^ (3 : ℝ) * Real.exp (-(1 / 16) * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (1 / 16) (by norm_num)
  have hg : Tendsto (fun x : ℝ => 1 - 16 * Real.exp (-((21 / 400) * x)) -
      k * (x ^ (3 : ℝ) * Real.exp (-(1 / 16) * x))) atTop (𝓝 (1 - 16 * 0 - k * 0)) :=
    (tendsto_const_nhds.sub (e1.const_mul 16)).sub (e2.const_mul k)
  simp only [mul_zero, sub_zero] at hg
  have hexp : Tendsto (fun x : ℝ => Real.exp (x / 16)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  have := hexp.atTop_mul_pos one_pos hg
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h3 : x ^ (3 : ℝ) = x ^ 3 := by exact_mod_cast Real.rpow_natCast x 3
  rw [h3]
  have a1 : Real.exp (x / 16) * Real.exp (-((21 / 400) * x)) = Real.exp (x / 100) := by
    rw [← Real.exp_add]; congr 1; ring
  have a2 : Real.exp (x / 16) * Real.exp (-(1 / 16) * x) = 1 := by
    rw [← Real.exp_add, show x / 16 + -(1 / 16) * x = 0 by ring, Real.exp_zero]
  calc Real.exp (x / 16) * (1 - 16 * Real.exp (-((21 / 400) * x)) - k * (x ^ 3 * Real.exp (-(1 / 16) * x)))
      = Real.exp (x / 16) - 16 * (Real.exp (x / 16) * Real.exp (-((21 / 400) * x))) -
          k * x ^ 3 * (Real.exp (x / 16) * Real.exp (-(1 / 16) * x)) := by ring
    _ = _ := by rw [a1, a2]; ring

/-- `ϑ r - 16 R - k J → ∞` for every `k` (the corresponding source passage). -/
theorem thetaC_mul_rC_sub_tendsto (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) (k : ℝ) :
    Tendsto (fun N => thetaC N (ν N) * rC N (ν N) - 16 * RParam N (ν N) - k * Jc N) 𝓕 atTop := by
  obtain ⟨c, hc, hcL⟩ := hcond
  have hJ : Tendsto Jc 𝓕 atTop := tendsto_Jc.mono_left h𝓕
  have hlow := growth_lower hc h𝓕 hcL
  have hev := cube_parameters_eventually hpos h𝓕 hL ⟨c, hc, hcL⟩
  have hLtop : Tendsto (fun N => Lc N (ν N)) 𝓕 atTop := tendsto_atTop_of_lower hc hJ hlow
  have hmain := (tendsto_exp_sub_poly (|k| / c ^ 3) (by positivity)).comp hLtop
  refine tendsto_atTop_mono' 𝓕 ?_ hmain
  filter_upwards [hev, hlow, hJ.eventually_gt_atTop 0,
    Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N h hl hJ0 hN
  have hR : RParam N (ν N) = Real.exp (Lc N (ν N) / 100) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR, _⟩ := h
    exact hR
  have htr := thetaC_mul_rC (ν := ν N) hN
  simp only [Function.comp]
  rw [htr, hR]
  have hJle : Jc N ≤ (Lc N (ν N) / c) ^ 3 := by
    have h1 : Jc N ^ (1 / 3 : ℝ) ≤ Lc N (ν N) / c := by rw [le_div_iff₀ hc]; linarith
    have h2 : Jc N = (Jc N ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; norm_num
    rw [h2]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hJ0.le _) h1 3
  have : k * Jc N ≤ |k| / c ^ 3 * Lc N (ν N) ^ 3 := by
    calc k * Jc N ≤ |k| * Jc N := mul_le_mul_of_nonneg_right (le_abs_self k) hJ0.le
      _ ≤ |k| * (Lc N (ν N) / c) ^ 3 := mul_le_mul_of_nonneg_left hJle (abs_nonneg k)
      _ = |k| / c ^ 3 * Lc N (ν N) ^ 3 := by rw [div_pow]; ring
  linarith

/-- `a^{-3/p} ≤ e^{J/p}` (the corresponding source passage). -/
theorem aC_rpow_le_exp (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    ∀ᶠ N in 𝓕, aC N (ν N) ^ (-3 / pC N) ≤ Real.exp (Jc N / pC N) := by
  have hev := cube_parameters_eventually hpos h𝓕 hL hcond
  filter_upwards [hev, Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N h hN
  obtain ⟨_, _, ha, _, _, _, _, _, _, hainv, _⟩ := h
  have hp : 0 < pC N := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h3 : 0 ≤ 3 / pC N := by positivity
  have e1 : aC N (ν N) ^ (-3 / pC N) = (aC N (ν N))⁻¹ ^ (3 / pC N) := by
    rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]; congr 1; ring
  rw [e1]
  calc (aC N (ν N))⁻¹ ^ (3 / pC N) ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 / pC N) :=
        Real.rpow_le_rpow (by positivity) hainv h3
    _ = Real.exp (Jc N / pC N) := by
        have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
        rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos]
        congr 1
        unfold Jc; field_simp

/-- `r / b = q e^{-L/16}` (the corresponding source passage). -/
theorem rC_div_bC {N : ℕ} {ν : ℝ} (hN : 1 ≤ N) (hν : 0 < ν) :
    rC N ν / bC N ν = (qC N : ℝ) * Real.exp (-(Lc N ν / 16)) := by
  unfold bC
  rw [rC_eq hN, sqrt_nu_eq hN hν, div_div_eq_mul_div, mul_comm, mul_div_assoc]
  congr 1
  rw [← Real.exp_sub]; congr 1; ring

/-- `7 J/p + C_v √p = (7 + C_v) J^{1/3}` once `J ≥ 2^{3/2}` (so that `p = J^{2/3}`) (the corresponding source passage). -/
theorem seven_J_div_p_add {N : ℕ} {Cv : ℝ} (hJ : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ Jc N) :
    7 * Jc N / pC N + Cv * Real.sqrt (pC N) = (7 + Cv) * Jc N ^ (1 / 3 : ℝ) := by
  have hJ0 : 0 < Jc N := lt_of_lt_of_le (by positivity) hJ
  have h2 : (2 : ℝ) ≤ Jc N ^ (2 / 3 : ℝ) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ Jc N ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hJ (by norm_num)
  have hp : pC N = Jc N ^ (2 / 3 : ℝ) := by unfold pC; exact max_eq_right h2
  have hsq : Real.sqrt (pC N) = Jc N ^ (1 / 3 : ℝ) := by
    rw [hp, Real.sqrt_eq_rpow, ← Real.rpow_mul hJ0.le]; norm_num
  have hdiv : Jc N / pC N = Jc N ^ (1 / 3 : ℝ) := by
    rw [hp, div_eq_iff (Real.rpow_pos_of_pos hJ0 _).ne', ← Real.rpow_add hJ0]
    norm_num
  rw [mul_div_assoc, hdiv, hsq]; ring

end

end TerminalFieldCoulomb.Cube
