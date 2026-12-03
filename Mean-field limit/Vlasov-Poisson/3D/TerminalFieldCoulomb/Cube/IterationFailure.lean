import Mathlib
import TerminalFieldCoulomb.Cube.ParametersConsumers

/-!
# Failure-probability bookkeeping of `cube_iteration` (manuscript the corresponding source passage)

Source (the corresponding source passage): "The error probability is `O_T(N^{-8})` because the bounded-energy event has
exponentially small failure probability, and both exponential tails after the unions are smaller
than any inverse power."

This file proves exactly that bookkeeping, independently of `cube_volterra`'s final statement.
The three failure events are those exported by the proved nodes

* `Cube.cube_occupation`: `P(𝓔_Nᶜ) ≤ e^{-c_T N/ν}` and the occupation event of probability at most
  `C_P N^{110} e^{-c_p N a³}`;
* `Cube.cube_mesh_residual`: the mesh-residual event of probability at most
  `C (81 |M| N^{36}) e^{16 R - ϑ r}` (with `|M| ≤ C_M N^{20}` for the occupation mesh).

`cube_failure_terms_le` shows that, eventually along any `𝓕 ≤ atTop` on which
`L ≤ J^{3/4}` holds eventually (under `cube:condition`), each of the three real bounds is at most
`1 / N^8`; `cube_failure_prob_le` is the union bound, giving probability at most `3 / N^8`.
The inclusion of the clip-activation event in the union of the three events is the content of the
iteration itself and is not asserted here.
-/

namespace TerminalFieldCoulomb.Cube

open Filter Topology MeasureTheory
open scoped ENNReal
open TerminalFieldCoulomb.Prep

/-- Union bound for three events. -/
theorem measure_le_of_subset_union_three {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    {A B C S : Set Ω} {x y z : ℝ≥0∞} (hS : S ⊆ A ∪ B ∪ C) (hA : P A ≤ x) (hB : P B ≤ y)
    (hC : P C ≤ z) : P S ≤ x + y + z :=
  (measure_mono hS).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hA hB)) hC))

/-- `K N^k e^{-Y} ≤ N^{-8}` when `K ≤ N` and `Y ≥ (k+9) log N`. -/
theorem const_pow_exp_neg_le {N : ℕ} (hN : 1 ≤ N) {K Y : ℝ} {k : ℕ} (hK0 : 0 ≤ K)
    (hK : K ≤ N) (hY : ((k : ℝ) + 9) * Jc N ≤ Y) :
    K * (N : ℝ) ^ k * Real.exp (-Y) ≤ 1 / (N : ℝ) ^ 8 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNe := N_eq hN
  rw [le_div_iff₀ (by positivity)]
  have hpow : (N : ℝ) ^ k * (N : ℝ) ^ 8 = Real.exp (((k : ℝ) + 8) * Jc N) := by
    rw [← pow_add, hNe, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hexp : Real.exp (-Y) ≤ Real.exp (-(((k : ℝ) + 9) * Jc N)) :=
    Real.exp_le_exp.2 (by linarith)
  calc K * (N : ℝ) ^ k * Real.exp (-Y) * (N : ℝ) ^ 8
      = K * ((N : ℝ) ^ k * (N : ℝ) ^ 8) * Real.exp (-Y) := by ring
    _ = K * Real.exp (((k : ℝ) + 8) * Jc N) * Real.exp (-Y) := by rw [hpow]
    _ ≤ K * Real.exp (((k : ℝ) + 8) * Jc N) * Real.exp (-(((k : ℝ) + 9) * Jc N)) := by gcongr
    _ = K * (N : ℝ)⁻¹ := by
        rw [mul_assoc, ← Real.exp_add]
        have : ((k : ℝ) + 8) * Jc N + -(((k : ℝ) + 9) * Jc N) = -Jc N := by ring
        rw [this, Real.exp_neg, ← hNe]
    _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hN0]; exact hK

/-- `M log N ≤ c N` eventually, for `c > 0`. -/
theorem eventually_mul_Jc_le {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, M * Jc N ≤ c * N := by
  have hε : 0 < c / (|M| + 1) := by positivity
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.def hε)
  filter_upwards [h2, eventually_ge_atTop 1] with N hN hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hJ0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1'
  have hN' : Real.log (N : ℝ) ≤ c / (|M| + 1) * N := by
    have h := hN
    simp only [id, Real.norm_eq_abs] at h
    rwa [abs_of_nonneg hJ0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ))] at h
  show M * Real.log (N : ℝ) ≤ c * N
  have hM : M * Real.log (N : ℝ) ≤ (|M| + 1) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) hJ0
  calc M * Real.log (N : ℝ) ≤ (|M| + 1) * Real.log (N : ℝ) := hM
    _ ≤ (|M| + 1) * (c / (|M| + 1) * N) := mul_le_mul_of_nonneg_left hN' (by positivity)
    _ = c * N := by field_simp

section Terms

variable {ν : ℕ → ℝ} {𝓕 : Filter ℕ}

/-- **Failure terms of `cube_iteration`** (the corresponding source passage).  With `cube:condition`, `L ≤ J^{3/4}` along `𝓕`
and any constants, each of the three exponential failure bounds of the proved nodes is eventually at
most `1 / N^8`:
the energy-event bound `e^{-c_T N/ν}`, the occupation bound `C_P N^{110} e^{-c_p N a³}`, and the
mesh-residual bound `C (81 m N^{36}) e^{16R - ϑ r}` for every `0 ≤ m ≤ C_M N^{20}`. -/
theorem cube_failure_terms_le (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {cT cp : ℝ} (hcT : 0 < cT) (hcp : 0 < cp) {CP CM C : ℝ} (hCP0 : 0 ≤ CP) (hCM0 : 0 ≤ CM)
    (hC0 : 0 ≤ C) :
    ∀ᶠ N : ℕ in 𝓕,
      Real.exp (-(cT * N / ν N)) ≤ 1 / (N : ℝ) ^ 8 ∧
      CP * (N : ℝ) ^ 110 * Real.exp (-(cp * (N * aC N (ν N) ^ 3))) ≤ 1 / (N : ℝ) ^ 8 ∧
      ∀ m : ℝ, 0 ≤ m → m ≤ CM * (N : ℝ) ^ 20 →
        C * (81 * m * (N : ℝ) ^ 36) *
          Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N)) ≤ 1 / (N : ℝ) ^ 8 := by
  have hev := cube_parameters_eventually hpos h𝓕 hL hcond
  have hJ : Tendsto Jc 𝓕 atTop := tendsto_Jc.mono_left h𝓕
  have hN1 : ∀ᶠ N in 𝓕, 1 ≤ N := Filter.Eventually.filter_mono h𝓕 (eventually_ge_atTop 1)
  have hNtop : Tendsto (fun N : ℕ => (N : ℝ)) 𝓕 atTop :=
    tendsto_natCast_atTop_atTop.comp h𝓕
  -- term 1
  have e1 : ∀ᶠ N in 𝓕, 9 * Jc N ≤ cT * N :=
    Filter.Eventually.filter_mono h𝓕 (eventually_mul_Jc_le hcT 9)
  -- term 2
  have e2 := (N_mul_a_cube_div_J_tendsto hpos h𝓕 hcond).eventually_ge_atTop (119 / cp)
  -- term 3
  have e3 := (thetaC_mul_rC_sub_tendsto hpos h𝓕 hL hcond 65).eventually_ge_atTop 0
  have hCP : ∀ᶠ N : ℕ in 𝓕, CP ≤ N := hNtop.eventually_ge_atTop _
  have hC3 : ∀ᶠ N : ℕ in 𝓕, C * (81 * CM) ≤ N := hNtop.eventually_ge_atTop _
  filter_upwards [hev, hN1, e1, e2, e3, hCP, hC3, hJ.eventually_gt_atTop 0] with N h hN h1 h2 h3 hcp' hc3 hJ0
  have hν1 : ν N ≤ 1 := h.2.2.2.2.2.1
  have hνpos := hpos N hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_⟩
  · have := const_pow_exp_neg_le (N := N) hN (K := 1) (Y := cT * N / ν N) (k := 0) zero_le_one
      hNr (by
        have : cT * N ≤ cT * N / ν N := by
          rw [le_div_iff₀ hνpos]; nlinarith [mul_pos hcT (by linarith : (0 : ℝ) < N)]
        push_cast; linarith)
    simpa using this
  · have hX : 119 * Jc N ≤ cp * (N * aC N (ν N) ^ 3) := by
      have : 119 / cp * Jc N ≤ N * aC N (ν N) ^ 3 := by
        rwa [le_div_iff₀ hJ0] at h2
      have h' := mul_le_mul_of_nonneg_left this hcp.le
      calc 119 * Jc N = cp * (119 / cp * Jc N) := by field_simp
        _ ≤ _ := h'
    exact const_pow_exp_neg_le (N := N) hN (k := 110) (K := CP) hCP0 hcp' (by push_cast; linarith)
  · intro m hm0 hmM
    have hK0 : 0 ≤ C * (81 * CM) := by positivity
    have key := const_pow_exp_neg_le (N := N) hN (K := C * (81 * CM))
      (Y := thetaC N (ν N) * rC N (ν N) - 16 * RParam N (ν N)) (k := 56) hK0 hc3
      (by push_cast; linarith)
    refine le_trans ?_ key
    have hexp : Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N)) =
        Real.exp (-(thetaC N (ν N) * rC N (ν N) - 16 * RParam N (ν N))) := by
      congr 1; ring
    rw [hexp]
    calc C * (81 * m * (N : ℝ) ^ 36) *
          Real.exp (-(thetaC N (ν N) * rC N (ν N) - 16 * RParam N (ν N)))
        ≤ C * (81 * (CM * (N : ℝ) ^ 20) * (N : ℝ) ^ 36) *
          Real.exp (-(thetaC N (ν N) * rC N (ν N) - 16 * RParam N (ν N))) := by gcongr
      _ = _ := by ring

/-- **Union bound with the three exponential tails** (the corresponding source passage): along `𝓕`, an event contained in the
union of the three failure events has probability at most `3 / N^8`, given the probability bounds
exported by `cube_occupation` and `cube_mesh_residual`. -/
theorem cube_failure_prob_le (hpos : ∀ N, 1 ≤ N → 0 < ν N) (h𝓕 : 𝓕 ≤ atTop)
    (hL : ∀ᶠ N in 𝓕, Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ))
    (hcond : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ))
    {cT cp : ℝ} (hcT : 0 < cT) (hcp : 0 < cp) {CP CM C : ℝ} (hCP0 : 0 ≤ CP) (hCM0 : 0 ≤ CM)
    (hC0 : 0 ≤ C) :
    ∀ᶠ N : ℕ in 𝓕, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (E O Mb S : Set Ω) (m : ℝ), 0 ≤ m → m ≤ CM * (N : ℝ) ^ 20 →
      S ⊆ Eᶜ ∪ O ∪ Mb →
      P Eᶜ ≤ ENNReal.ofReal (Real.exp (-(cT * N / ν N))) →
      P O ≤ ENNReal.ofReal (CP * (N : ℝ) ^ 110 * Real.exp (-(cp * (N * aC N (ν N) ^ 3)))) →
      P Mb ≤ ENNReal.ofReal (C * (81 * m * (N : ℝ) ^ 36) *
        Real.exp (16 * RParam N (ν N) - thetaC N (ν N) * rC N (ν N))) →
      P S ≤ ENNReal.ofReal (3 / (N : ℝ) ^ 8) := by
  filter_upwards [cube_failure_terms_le hpos h𝓕 hL hcond hcT hcp hCP0 hCM0 hC0] with N h
  intro Ω _ P E O Mb S m hm0 hmM hS hE hO hM
  obtain ⟨h1, h2, h3⟩ := h
  have hN8 : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 8 := by positivity
  refine (measure_le_of_subset_union_three P hS hE hO hM).trans ?_
  calc _ ≤ ENNReal.ofReal (1 / (N : ℝ) ^ 8) + ENNReal.ofReal (1 / (N : ℝ) ^ 8) +
        ENNReal.ofReal (1 / (N : ℝ) ^ 8) := by
        exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2))
          (ENNReal.ofReal_le_ofReal (h3 m hm0 hmM))
    _ = ENNReal.ofReal (3 / (N : ℝ) ^ 8) := by
        rw [← ENNReal.ofReal_add hN8 hN8, ← ENNReal.ofReal_add (add_nonneg hN8 hN8) hN8]
        congr 1; ring

end Terms

end TerminalFieldCoulomb.Cube
