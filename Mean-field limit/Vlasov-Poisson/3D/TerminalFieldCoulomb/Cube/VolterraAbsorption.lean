import Mathlib
import TerminalFieldCoulomb.Cube.Parameters
import TerminalFieldCoulomb.Cube.VolterraIterate

/-!
# Discharge of the absorption in the Volterra iteration (`cube_iteration`, the corresponding source passage--the corresponding source passage)

Source (the corresponding source passage--the corresponding source passage): "`‖D_t‖_p ≤ C_T(r e^{6J/p} + N⁻³ + p a²) + ...`" and "Since `L = o(J)`,
`p a² = o(r)`."  `Cube/VolterraIterate.volterra_sup_bound` carries the absorption
`N⁻³ + p a² + N⁻¹⁰ ≤ r e^{6J/p}` as a helper-level hypothesis.  It is discharged here from
`cube_parameters` (`Cube/Parameters`): with the source's `r = H e^{7L/16}`, `H = N^{-1/3}`,
`p = max (2, J^{2/3})`, `a = H e^{L/4}`, `J = log N`, along every filter `𝓕 ≤ atTop` on which
`L ≤ J^{3/4}` eventually, under `cube:condition` (some `c > 0`).

* `cube_absorption`: eventually `N⁻³ + p a² + N⁻¹⁰ ≤ r e^{6J/p}`;
* `cube_p_ge_six`: eventually `6 ≤ p` (the corresponding source passage);
* `cube_p_mul_b_le`: eventually `p b ≤ N⁹` (bookkeeping of A123);
* `cube_aC_inv_cube_le`: eventually `a⁻³ ≤ N` (A127);
* `volterra_sup_bound_cube`: `volterra_sup_bound` at the cube parameters, with no absorption
  hypothesis.
-/

namespace TerminalFieldCoulomb.Cube

open Filter Topology MeasureTheory Set
open TerminalFieldCoulomb.Prep

section

variable {ν : ℕ → ℝ} {𝓕 : Filter ℕ}

/-- `N⁻³ ≤ r e^{-8J/3}` once `L ≥ 0` (here `r = exp (7L/16 - J/3)`, `N⁻³ = e^{-3J}`). -/
theorem inv_pow_three_le_rC_mul {N : ℕ} {ν' : ℝ} (hN : 1 ≤ N) (hL : 0 ≤ Lc N ν') :
    ((N : ℝ) ^ 3)⁻¹ ≤ rC N ν' * Real.exp (-(8 * Jc N / 3)) := by
  have hN3 : ((N : ℝ) ^ 3)⁻¹ = Real.exp (-(3 * Jc N)) := by
    rw [N_eq hN, ← Real.exp_nat_mul, ← Real.exp_neg]
    push_cast
    rfl
  rw [hN3, rC_eq hN, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- **The absorption of the corresponding source passage--the corresponding source passage, with arbitrary fixed constants.**  Along every `𝓕 ≤ atTop`
with `L ≤ J^{3/4}` eventually, under `cube:condition` (some `c > 0`), for all fixed `c₃, c_a, c₁₀ ≥ 0`
(chosen before `N`), eventually `c₃ N⁻³ + c_a p a² + c₁₀ N⁻¹⁰ ≤ r e^{6J/p}`. -/
theorem cube_absorption (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {c₃ ca c₁₀ : ℝ} (hc₃ : 0 ≤ c₃) (hca : 0 ≤ ca) (hc₁₀ : 0 ≤ c₁₀) :
    ∀ᶠ N : ℕ in 𝓕, c₃ * ((N : ℝ) ^ 3)⁻¹ + ca * (pC N * aC N (ν N) ^ 2) +
        c₁₀ * ((N : ℝ) ^ 10)⁻¹ ≤ rC N (ν N) * Real.exp (6 * Jc N / pC N) := by
  have hev := cube_parameters_eventually hpos h𝓕 hL hcond
  have hlim := (cube_parameters_limits hpos h𝓕 hL hcond).2.2.2.2.2.2.2.2.1
  have hJ : Tendsto Jc 𝓕 atTop := tendsto_Jc.mono_left h𝓕
  have hsmall : ∀ᶠ N in 𝓕, pC N * aC N (ν N) ^ 2 / rC N (ν N) < 1 / (3 * (ca + 1)) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  have hexp0 : Tendsto (fun N => Real.exp (-(8 * Jc N / 3))) 𝓕 (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((hJ.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).atTop_div_const (by norm_num))
  have hexpsmall : ∀ᶠ N in 𝓕, Real.exp (-(8 * Jc N / 3)) < 1 / (3 * (c₃ + c₁₀ + 1)) :=
    hexp0.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev, hsmall, hexpsmall, hJ.eventually_ge_atTop 1,
    Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N h hs he hJ1 hN
  have hL0 : 0 < Lc N (ν N) := h.1
  have hrpos : 0 < rC N (ν N) := rC_pos hN
  have hp0 : 0 < pC N := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr3 := inv_pow_three_le_rC_mul (ν' := ν N) hN hL0.le
  have hN10 : ((N : ℝ) ^ 10)⁻¹ ≤ ((N : ℝ) ^ 3)⁻¹ := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN1 (by norm_num))
  have hs' : pC N * aC N (ν N) ^ 2 ≤ rC N (ν N) / (3 * (ca + 1)) := by
    rw [div_lt_iff₀ hrpos] at hs
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hs.le (by positivity : (0 : ℝ) ≤ 3 * (ca + 1))
    calc pC N * aC N (ν N) ^ 2 * (3 * (ca + 1))
        ≤ 1 / (3 * (ca + 1)) * rC N (ν N) * (3 * (ca + 1)) := this
      _ = rC N (ν N) := by field_simp
  have hA : ca * (pC N * aC N (ν N) ^ 2) ≤ rC N (ν N) / 3 := by
    calc ca * (pC N * aC N (ν N) ^ 2) ≤ ca * (rC N (ν N) / (3 * (ca + 1))) :=
          mul_le_mul_of_nonneg_left hs' hca
      _ = rC N (ν N) / 3 * (ca / (ca + 1)) := by field_simp
      _ ≤ rC N (ν N) / 3 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = rC N (ν N) / 3 := mul_one _
  have hexp : 1 ≤ Real.exp (6 * Jc N / pC N) :=
    Real.one_le_exp (by have : 0 ≤ Jc N := by linarith
                        positivity)
  have hB : (c₃ + c₁₀) * ((N : ℝ) ^ 3)⁻¹ ≤ rC N (ν N) / 3 * 1 := by
    have h1 : ((N : ℝ) ^ 3)⁻¹ ≤ rC N (ν N) * (1 / (3 * (c₃ + c₁₀ + 1))) :=
      hr3.trans (mul_le_mul_of_nonneg_left he.le hrpos.le)
    calc (c₃ + c₁₀) * ((N : ℝ) ^ 3)⁻¹
        ≤ (c₃ + c₁₀) * (rC N (ν N) * (1 / (3 * (c₃ + c₁₀ + 1)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = rC N (ν N) / 3 * ((c₃ + c₁₀) / (c₃ + c₁₀ + 1)) := by field_simp
      _ ≤ rC N (ν N) / 3 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
  have hC : c₃ * ((N : ℝ) ^ 3)⁻¹ + c₁₀ * ((N : ℝ) ^ 10)⁻¹ ≤ (c₃ + c₁₀) * ((N : ℝ) ^ 3)⁻¹ := by
    have := mul_le_mul_of_nonneg_left hN10 hc₁₀
    linarith
  calc c₃ * ((N : ℝ) ^ 3)⁻¹ + ca * (pC N * aC N (ν N) ^ 2) + c₁₀ * ((N : ℝ) ^ 10)⁻¹
      ≤ rC N (ν N) / 3 + rC N (ν N) / 3 := by linarith
    _ ≤ rC N (ν N) := by linarith
    _ = rC N (ν N) * 1 := (mul_one _).symm
    _ ≤ rC N (ν N) * Real.exp (6 * Jc N / pC N) := mul_le_mul_of_nonneg_left hexp hrpos.le

/-- `p ≥ 6` eventually (the corresponding source passage, "for large `N`, `p ≥ 6`"). -/
theorem cube_p_ge_six (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    ∀ᶠ N in 𝓕, (6 : ℝ) ≤ pC N := by
  filter_upwards [cube_parameters_eventually hpos h𝓕 hL hcond] with N h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `a⁻³ ≤ N` eventually (from `a⁻¹ ≤ N^{1/3}`; A127: "`a⁻³ ≤ N`"). -/
theorem cube_aC_inv_cube_le (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    ∀ᶠ N in 𝓕, (aC N (ν N))⁻¹ ^ 3 ≤ (N : ℝ) := by
  filter_upwards [cube_parameters_eventually hpos h𝓕 hL hcond,
    Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N h hN
  have hainv : (aC N (ν N))⁻¹ ≤ (N : ℝ) ^ (1 / 3 : ℝ) := h.2.2.2.2.2.2.2.2.2.1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : 0 ≤ (aC N (ν N))⁻¹ := (inv_pos.2 h.2.2.1).le
  calc (aC N (ν N))⁻¹ ^ 3 ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ h0 hainv 3
    _ = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num

/-- `p b ≤ N⁹` eventually (A123/A127 bookkeeping: `b ≤ √ν / 4 ≤ 1` and `p ≤ N`). -/
theorem cube_p_mul_b_le (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ)) :
    ∀ᶠ N in 𝓕, pC N * bC N (ν N) ≤ (N : ℝ) ^ 9 := by
  have hJ : Tendsto Jc 𝓕 atTop := tendsto_Jc.mono_left h𝓕
  filter_upwards [cube_parameters_eventually hpos h𝓕 hL hcond, hJ.eventually_ge_atTop 1,
    Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 2)] with N h hJ1 hN2
  have hν1 : ν N ≤ 1 := h.2.2.2.2.2.1
  have hq4 : (4 : ℝ) ≤ qC N := h.2.2.2.2.2.2.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hb : bC N (ν N) ≤ 1 := by
    unfold bC
    have hs : Real.sqrt (ν N) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hν1
    rw [div_le_one (by linarith)]
    linarith
  have hb0 : 0 ≤ bC N (ν N) := by
    unfold bC
    exact div_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hpN : pC N ≤ N := by
    unfold pC
    refine max_le hN2' ?_
    have h1 : Jc N ^ (2 / 3 : ℝ) ≤ Jc N ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    rw [Real.rpow_one] at h1
    refine h1.trans ?_
    unfold Jc
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N by linarith)
    linarith
  calc pC N * bC N (ν N) ≤ (N : ℝ) * 1 :=
        mul_le_mul hpN hb hb0 (by linarith)
    _ ≤ (N : ℝ) ^ 9 := by rw [mul_one]; exact le_self_pow₀ hN1 (by norm_num)

/-- `volterra_sup_bound` at the cube parameters, with the absorption discharged
(`cube_absorption`, `c_a = 1`): for constants `T, K₁, K, c₃, c₁₀ ≥ 0` fixed before `N`, eventually
along `𝓕` (with `p ≥ 6`), every a.e.-measurable bounded `u ≥ 0` on `[0,T]` satisfying the Volterra
inequality with `r = rC`, `J = Jc`, `p = pC`, `a = aC` and error terms `Nm3 ≤ c₃ N⁻³`,
`Nm10 ≤ c₁₀ N⁻¹⁰` obeys `u t ≤ (2K₁ + 1) r exp (6J/p + √K √p T)`. -/
theorem volterra_sup_bound_cube (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {T K₁ K c₃ c₁₀ : ℝ} (hK₁ : 0 ≤ K₁) (hK : 0 ≤ K) (hT : 0 ≤ T) (hc₃ : 0 ≤ c₃)
    (hc₁₀ : 0 ≤ c₁₀) :
    ∀ᶠ N : ℕ in 𝓕, (6 : ℝ) ≤ pC N ∧
      ∀ (u : ℝ → ℝ) (Nm3 Nm10 M : ℝ), 0 ≤ Nm3 → 0 ≤ Nm10 →
        Nm3 ≤ c₃ * ((N : ℝ) ^ 3)⁻¹ → Nm10 ≤ c₁₀ * ((N : ℝ) ^ 10)⁻¹ →
        AEStronglyMeasurable u (volume.restrict (Icc 0 T)) →
        (∀ s ∈ Icc 0 T, 0 ≤ u s) → (∀ s ∈ Icc 0 T, u s ≤ M) →
        (∀ t ∈ Icc 0 T, u t ≤ K₁ * (rC N (ν N) * Real.exp (6 * Jc N / pC N) + Nm3 +
            pC N * aC N (ν N) ^ 2) + Nm10 +
          K * pC N * ∫ s in (0 : ℝ)..t, (t - s) * u s) →
        ∀ t ∈ Icc 0 T, u t ≤ (2 * K₁ + 1) * rC N (ν N) *
          Real.exp (6 * Jc N / pC N + Real.sqrt K * Real.sqrt (pC N) * T) := by
  filter_upwards [cube_absorption hpos h𝓕 hL hcond hc₃ zero_le_one hc₁₀,
    cube_p_ge_six hpos h𝓕 hL hcond,
    Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)] with N habs h6 hN
  refine ⟨h6, fun u Nm3 Nm10 M h3 h10 h3le h10le hmeas hu0 hM hineq => ?_⟩
  refine volterra_sup_bound hK₁ hK (by linarith) hT (rC_pos hN).le h3 h10 hmeas hu0 hM hineq ?_
  linarith

end

end TerminalFieldCoulomb.Cube
