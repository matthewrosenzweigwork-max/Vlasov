module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Lane H checked helper: lem:packet scalar leaves P1, P2, P3, P4
Author: worker-H (Claude Opus 5.5), 2026-12-15. Reviewer: C (lem:packet).
Node plan: Workers/H/notes/LEMPACKET_NODES.txt (e8dd0c12…).
* P1 `integral_one_sub_rpow`, `integral_one_sub_rpow_le` (eq:integrability, l.7344-7347):
  `∫_0^1 (1-u)^(s-1-δ) du = 1/(s-δ)` and `∫_0^u ≤ 1/(s-δ)` for `0 ≤ u ≤ 1`, `δ < s`.
* P2 `exists_sigma` (l.7523-7527): `∃ σ, 0 < σ ∧ σ < 2 ∧ σ ≤ s ∧ s + 2 - d ≤ σ` for `2 ≤ d`, `0 < s < d`.
* P3 `time_integral_le` (l.7579-7586), with helper `rpow_le_max_mul`:
  `∫_0^τ (τ-u)^(1-σ)(1-u)^(s-2-δ) du ≤ max 1 (2^(s-2-δ)) (1/(2-σ) + 1/δ) q^(-δ)`, `τ = 1 - q`, `q ≤ τ`.
* P4 `green_le` (l.7400-7404): `min u v * (τ - max u v) / τ ≤ τ - u`; `prop_kernel_le` (l.7491-7496):
  `(t - v) * (v - u) / (t - u) ≤ 1 - v`.
Scalar facts only; no frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open intervalIntegral Set

/-- P1, partial form: `∫_0^u (1-v)^(e-1) dv = (1 - (1-u)^e)/e` for `0 < e`. -/
theorem integral_one_sub_rpow_eq {e u : ℝ} (he : 0 < e) :
    ∫ v in (0 : ℝ)..u, (1 - v) ^ (e - 1) = (1 - (1 - u) ^ e) / e := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (e - 1)) (1 : ℝ),
    integral_rpow (Or.inl (by linarith))]
  simp only [sub_zero, sub_add_cancel, Real.one_rpow]

/-- P1 (eq:integrability): `∫_0^1 (1-u)^(s-1-δ) du = 1/(s-δ)`. -/
theorem integral_one_sub_rpow {s δ : ℝ} (hδ : δ < s) :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ (s - 1 - δ) = 1 / (s - δ) := by
  have he : 0 < s - δ := by linarith
  have h := integral_one_sub_rpow_eq (u := 1) he
  have hx : s - δ - 1 = s - 1 - δ := by ring
  rw [hx] at h
  rw [h, sub_self, Real.zero_rpow he.ne']
  simp

/-- P1, on `[0,u]`: the integral is at most `1/(s-δ)`. -/
theorem integral_one_sub_rpow_le {s δ u : ℝ} (hδ : δ < s) (hu1 : u ≤ 1) :
    ∫ v in (0 : ℝ)..u, (1 - v) ^ (s - 1 - δ) ≤ 1 / (s - δ) := by
  have he : 0 < s - δ := by linarith
  have h := integral_one_sub_rpow_eq (u := u) he
  have hx : s - δ - 1 = s - 1 - δ := by ring
  rw [hx] at h
  rw [h]
  apply div_le_div_of_nonneg_right _ he.le
  have : 0 ≤ (1 - u) ^ (s - δ) := Real.rpow_nonneg (by linarith) _
  linarith

/-- P2 (choice of `σ`, l.7523-7527). -/
theorem exists_sigma {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 2 ∧ σ ≤ s ∧ s + 2 - d ≤ σ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rcases lt_or_ge s 2 with h2 | h2
  · exact ⟨s, hs, h2, le_rfl, by linarith⟩
  · refine ⟨(max 0 (s + 2 - d) + 2) / 2, ?_, ?_, ?_, ?_⟩
    · have := le_max_left (0 : ℝ) (s + 2 - d)
      linarith
    · have : max 0 (s + 2 - d) < 2 := max_lt (by norm_num) (by linarith)
      linarith
    · have : max 0 (s + 2 - d) < 2 := max_lt (by norm_num) (by linarith)
      linarith
    · have := le_max_right (0 : ℝ) (s + 2 - d)
      linarith

/-- P4 (Dirichlet Green function bound, l.7404). -/
theorem green_le {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 ≤ u) (huτ : u ≤ τ) (hv : 0 ≤ v) (hvτ : v ≤ τ) :
    min u v * (τ - max u v) / τ ≤ τ - u := by
  rw [div_le_iff₀ hτ]
  have h1 : 0 ≤ min u v := le_min hu hv
  have h2 : min u v ≤ τ := (min_le_left u v).trans huτ
  have h3 : 0 ≤ τ - max u v := by have := max_le huτ hvτ; linarith
  have h4 : τ - max u v ≤ τ - u := by have := le_max_left u v; linarith
  calc min u v * (τ - max u v) ≤ τ * (τ - max u v) := mul_le_mul_of_nonneg_right h2 h3
    _ ≤ τ * (τ - u) := mul_le_mul_of_nonneg_left h4 hτ.le
    _ = (τ - u) * τ := mul_comm _ _

/-- P4 (propagator kernel, l.7493-7494): `(t-v)(v-u)/(t-u) ≤ 1 - v` for `v ≤ t ≤ 1`, `u < t`. -/
theorem prop_kernel_le {t u v : ℝ} (hut : u < t) (hvt : v ≤ t) (ht1 : t ≤ 1) :
    (t - v) * (v - u) / (t - u) ≤ 1 - v := by
  have hp : 0 < t - u := by linarith
  rw [div_le_iff₀ hp]
  have : (t - v) * (v - u) ≤ (t - v) * (t - u) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- P3 helper: `x^e ≤ max 1 (2^e) * a^e` for `a ≤ x ≤ 2a`, `0 < a`. -/
theorem rpow_le_max_mul {a x e : ℝ} (ha : 0 < a) (hax : a ≤ x) (hx2 : x ≤ 2 * a) :
    x ^ e ≤ max 1 (2 ^ e) * a ^ e := by
  have hx : 0 < x := ha.trans_le hax
  rcases le_or_gt 0 e with he | he
  · calc x ^ e ≤ (2 * a) ^ e := Real.rpow_le_rpow hx.le hx2 he
      _ = 2 ^ e * a ^ e := Real.mul_rpow (by norm_num) ha.le
      _ ≤ max 1 (2 ^ e) * a ^ e :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha.le _)
  · calc x ^ e ≤ a ^ e := Real.rpow_le_rpow_of_nonpos ha hax he.le
      _ = 1 * a ^ e := (one_mul _).symm
      _ ≤ max 1 (2 ^ e) * a ^ e :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha.le _)

/-- P3 (Step-3 time integral, l.7579-7586), with `τ = 1 - q`, `q ≤ τ`:
`∫_0^τ (τ-u)^(1-σ) (1-u)^(s-2-δ) du ≤ C q^(-δ)`, `C = max 1 (2^(s-2-δ)) (1/(2-σ) + 1/δ)`. -/
theorem time_integral_le {s σ δ q : ℝ} (hδ : 0 < δ) (hσ2 : σ < 2) (hσs : σ ≤ s) (hq : 0 < q)
    (hqτ : q ≤ 1 - q) :
    ∫ u in (0 : ℝ)..(1 - q), (1 - q - u) ^ (1 - σ) * (1 - u) ^ (s - 2 - δ) ≤
      max 1 (2 ^ (s - 2 - δ)) * (1 / (2 - σ) + 1 / δ) * q ^ (-δ) := by
  set e := s - 2 - δ with he_def
  set K : ℝ := max 1 ((2 : ℝ) ^ e) with hK_def
  set τ := 1 - q with hτ_def
  have hK : 0 ≤ K := le_max_of_le_left zero_le_one
  have hq1 : q ≤ 1 := by linarith
  have hτ0 : 0 < τ := by linarith
  have hτ1 : τ ≤ 1 := by linarith
  have hsub : ∫ u in (0 : ℝ)..τ, (τ - u) ^ (1 - σ) * (1 - u) ^ e =
      ∫ r in (0 : ℝ)..τ, r ^ (1 - σ) * (q + r) ^ e := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun r : ℝ => r ^ (1 - σ) * (q + r) ^ e) τ (a := 0) (b := τ)
    simp only [sub_zero, sub_self] at h
    rw [← h]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    show (τ - u) ^ (1 - σ) * (1 - u) ^ e = (τ - u) ^ (1 - σ) * (q + (τ - u)) ^ e
    rw [show q + (τ - u) = 1 - u by rw [hτ_def]; ring]
  rw [hsub]
  have hcont : ContinuousOn (fun r : ℝ => (q + r) ^ e) (uIcc 0 τ) := by
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) (fun r hr => Or.inl ?_)
    rw [uIcc_of_le hτ0.le] at hr
    have := hr.1
    exact (by linarith : (0 : ℝ) < q + r).ne'
  have hint : IntervalIntegrable (fun r : ℝ => r ^ (1 - σ) * (q + r) ^ e) MeasureTheory.volume 0 τ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn hcont
  have hint1 := hint.mono_set (c := 0) (d := q) (by
    rw [uIcc_of_le hq.le, uIcc_of_le hτ0.le]; exact Icc_subset_Icc le_rfl hqτ)
  have hint2 := hint.mono_set (c := q) (d := τ) (by
    rw [uIcc_of_le hqτ, uIcc_of_le hτ0.le]; exact Icc_subset_Icc hq.le le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  -- near part
  have h1 : ∫ r in (0 : ℝ)..q, r ^ (1 - σ) * (q + r) ^ e ≤ K * q ^ (-δ) * (1 / (2 - σ)) := by
    have hg : IntervalIntegrable (fun r : ℝ => K * q ^ e * r ^ (1 - σ)) MeasureTheory.volume 0 q :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hq.le hint1 hg (fun r hr => ?_)).trans ?_
    · have hr0 : 0 < r := hr.1
      have hb := rpow_le_max_mul (e := e) hq (by linarith : q ≤ q + r) (by linarith [hr.2] : q + r ≤ 2 * q)
      calc r ^ (1 - σ) * (q + r) ^ e ≤ r ^ (1 - σ) * (K * q ^ e) :=
            mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hr0.le _)
        _ = K * q ^ e * r ^ (1 - σ) := by ring
    · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
      have h2σ : 1 - σ + 1 = 2 - σ := by ring
      rw [h2σ, Real.zero_rpow (by linarith : (2 : ℝ) - σ ≠ 0), sub_zero]
      have hexp : q ^ e * q ^ (2 - σ) = q ^ (s - σ - δ) := by
        rw [← Real.rpow_add hq]; congr 1; rw [he_def]; ring
      have hle : q ^ (s - σ - δ) ≤ q ^ (-δ) :=
        Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith)
      have h2 : 0 < 2 - σ := by linarith
      calc K * q ^ e * (q ^ (2 - σ) / (2 - σ)) = K * (q ^ e * q ^ (2 - σ)) * (1 / (2 - σ)) := by ring
        _ = K * q ^ (s - σ - δ) * (1 / (2 - σ)) := by rw [hexp]
        _ ≤ K * q ^ (-δ) * (1 / (2 - σ)) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hK)
          exact (one_div_pos.2 h2).le
  -- far part
  have h2 : ∫ r in q..τ, r ^ (1 - σ) * (q + r) ^ e ≤ K * q ^ (-δ) * (1 / δ) := by
    have h0 : (0 : ℝ) ∉ uIcc q τ := by
      rw [uIcc_of_le hqτ]; intro h; linarith [h.1]
    have hg : IntervalIntegrable (fun r : ℝ => K * r ^ (-1 - δ)) MeasureTheory.volume q τ :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul _
    refine (intervalIntegral.integral_mono_on hqτ hint2 hg (fun r hr => ?_)).trans ?_
    · have hr0 : 0 < r := hq.trans_le hr.1
      have hb := rpow_le_max_mul (e := e) hr0 (by linarith : r ≤ q + r) (by linarith [hr.1] : q + r ≤ 2 * r)
      have hr1 : r ≤ 1 := hr.2.trans hτ1
      calc r ^ (1 - σ) * (q + r) ^ e ≤ r ^ (1 - σ) * (K * r ^ e) :=
            mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hr0.le _)
        _ = K * (r ^ (1 - σ) * r ^ e) := by ring
        _ = K * r ^ (s - σ - 1 - δ) := by
          rw [← Real.rpow_add hr0]; congr 2; rw [he_def]; ring
        _ ≤ K * r ^ (-1 - δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)) hK
    · rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, h0⟩)]
      have hx : -1 - δ + 1 = -δ := by ring
      rw [hx]
      have hτn : 0 ≤ τ ^ (-δ) := Real.rpow_nonneg hτ0.le _
      have hdiv : (τ ^ (-δ) - q ^ (-δ)) / -δ = (q ^ (-δ) - τ ^ (-δ)) * (1 / δ) := by
        field_simp; ring
      rw [hdiv, mul_assoc K]
      apply mul_le_mul_of_nonneg_left _ hK
      apply mul_le_mul_of_nonneg_right (by linarith) (one_div_pos.2 hδ).le
  calc _ ≤ K * q ^ (-δ) * (1 / (2 - σ)) + K * q ^ (-δ) * (1 / δ) := add_le_add h1 h2
    _ = K * (1 / (2 - σ) + 1 / δ) * q ^ (-δ) := by ring

end KineticRiesz.Impl.LaneH.Packet
