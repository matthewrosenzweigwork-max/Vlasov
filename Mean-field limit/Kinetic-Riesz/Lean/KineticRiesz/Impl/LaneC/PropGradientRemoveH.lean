module

public import KineticRiesz.Impl.LaneC.PropGradientRemoveG

/-!
# prop:gradient, node G6e (part 10): the clean integrated removal term (real-valued bound)

Author B. From `rem_term_pi_raw` (scale cutoff `n` and the dyadic scale sum still explicit) to a real-valued bound with a single constant
`C`: `exists_scale_cut` chooses the cutoff `n ≤ K₀⁺ log N / log 2 + 2` (`M ≥ N^{-K₀}`), the scale sum is bounded through
`dyadic_sum_pos_le` (`ρ = d - α > 1`), and the bad-event coefficient is the polynomial `Wn = 1 + (K₀⁺ log N / log 2 + 2) M^{-α}`.
All constants are independent of `N, H, M, t, b, r, h, u₀` (source l.2552-2585).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneM.Grad
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A dyadic cutoff `n` with `2^{-m} < M` for `m ≥ n`, of size at most `K₀⁺ log N / log 2 + 2` when `M ≥ N^{-K₀}`. -/
theorem exists_scale_cut {M N K₀ : ℝ} (hM : 0 < M) (hN : 1 ≤ N) (hMK : N ^ (-K₀) ≤ M) :
    ∃ n : ℕ, (∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) ∧
      (n : ℝ) ≤ max K₀ 0 / Real.log 2 * Real.log N + 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN0 : 0 < N := by linarith
  set x : ℝ := -Real.log M / Real.log 2 with hx
  refine ⟨⌈x⌉₊ + 1, fun m hm => ?_, ?_⟩
  · have h1 : x < (m : ℝ) := by
      have h3 : (⌈x⌉₊ : ℝ) + 1 ≤ m := by exact_mod_cast hm
      have h4 := Nat.le_ceil x
      linarith
    have h2 : -Real.log M < (m : ℝ) * Real.log 2 := by
      rw [hx, div_lt_iff₀ hl2] at h1
      exact h1
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc Real.exp (Real.log 2 * -(m : ℝ)) < Real.exp (Real.log M) := Real.exp_lt_exp.2 (by nlinarith)
      _ = M := Real.exp_log hM
  · have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
    have hlogM : -K₀ * Real.log N ≤ Real.log M := by
      have h5 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hMK
      rwa [Real.log_rpow hN0] at h5
    have h6 : -Real.log M ≤ max K₀ 0 * Real.log N := by
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left K₀ 0) hlogN]
    have hxle : x ≤ max K₀ 0 / Real.log 2 * Real.log N := by
      have h7 : x ≤ (max K₀ 0 * Real.log N) / Real.log 2 := by
        rw [hx]
        exact div_le_div_of_nonneg_right h6 hl2.le
      calc x ≤ (max K₀ 0 * Real.log N) / Real.log 2 := h7
        _ = max K₀ 0 / Real.log 2 * Real.log N := by ring
    have hnn : 0 ≤ max K₀ 0 / Real.log 2 * Real.log N :=
      mul_nonneg (div_nonneg (le_max_right _ _) hl2.le) hlogN
    have hc : (⌈x⌉₊ : ℝ) < max x 0 + 1 := by
      have h8 : ⌈x⌉₊ ≤ ⌈max x 0⌉₊ := Nat.ceil_mono (le_max_left _ _)
      have h9 := Nat.ceil_lt_add_one (le_max_right x 0)
      calc (⌈x⌉₊ : ℝ) ≤ ⌈max x 0⌉₊ := by exact_mod_cast h8
        _ < max x 0 + 1 := h9
    have h10 : max x 0 ≤ max K₀ 0 / Real.log 2 * Real.log N := max_le hxle hnn
    push_cast
    linarith

/-- The far-scale part of the scale sum: `∑ A L^{-α} Cb (2r)^d (2L)^d (2r)^d ≤ A Cb 2^{3d} (r^d)^2 r₀^ρ/(1-2^{-ρ})`. -/
theorem scale_sum_main {e r₀ r A Cb : ℝ} (hρ : 0 < rho d e) (hr0 : 0 < r) (hr₀ : 0 < r₀) (hA : 0 ≤ A)
    (hCb : 0 ≤ Cb) (S : Finset ℕ) (hS : ∀ m ∈ S, (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) :
    ∑ mm ∈ S, A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) *
        (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)) ≤
      A * Cb * 2 ^ (3 * d) * (r ^ d) ^ 2 * (r₀ ^ rho d e / (1 - (2 : ℝ) ^ (-(rho d e)))) := by
  have hterm : ∀ mm ∈ S, A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) *
        (Cb * ((2 * r) ^ d * (2 * (2 : ℝ) ^ (-(mm : ℝ))) ^ d * (2 * r) ^ d)) =
      (A * Cb * 2 ^ (3 * d) * (r ^ d) ^ 2) * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (rho d e) := by
    intro mm _
    have hL0 : 0 < (2 : ℝ) ^ (-(mm : ℝ)) := by positivity
    have hrho : rho d e = (d : ℝ) + (-(alpha d e)) := by unfold rho; ring
    have hLr : ((2 : ℝ) ^ (-(mm : ℝ))) ^ (rho d e) =
        ((2 : ℝ) ^ (-(mm : ℝ))) ^ d * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) := by
      rw [hrho, Real.rpow_add hL0, Real.rpow_natCast]
    rw [hLr]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (dyadic_sum_pos_le hρ hr₀ S hS) ?_
  positivity

/-- The bad-event coefficient: `∑ A L^{-α} ≤ n A M^{-α}` over the scales `M ≤ L`. -/
theorem scale_sum_beta {e M r₀ A : ℝ} (n : ℕ) (hα0 : 0 < alpha d e) (hM : 0 < M) (hA : 0 ≤ A) :
    ∑ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
      A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) ≤ (n : ℝ) * (A * M ^ (-(alpha d e))) := by
  have hb : ∀ mm ∈ (Finset.range n).filter
        (fun mm : ℕ => M ≤ (2 : ℝ) ^ (-(mm : ℝ)) ∧ (2 : ℝ) ^ (-(mm : ℝ)) ≤ r₀),
      A * ((2 : ℝ) ^ (-(mm : ℝ))) ^ (-(alpha d e)) ≤ A * M ^ (-(alpha d e)) := by
    intro mm hmm
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hM (Finset.mem_filter.1 hmm).2.1 (by linarith)) hA
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range n).le

/-- Conversion of the `ℝ≥0∞` majorant of `rem_term_pi_raw` to one `ofReal`. -/
theorem rhs_enn_eq (c Cq X E D1 B β : ℝ) (S : Finset ℕ) (a Db : ℕ → ℝ) (hc : 0 ≤ c) (hCq : 0 ≤ Cq)
    (hX : 0 ≤ X) (hE : 0 ≤ E) (hD1 : 0 ≤ D1) (hB : 0 ≤ B) (hβ : 0 ≤ β) (ha : ∀ m ∈ S, 0 ≤ a m)
    (hDb : ∀ m ∈ S, 0 ≤ Db m) :
    ENNReal.ofReal c * ENNReal.ofReal (Cq * X * E) * (ENNReal.ofReal X ^ 3 * (4 * ((2 * 2 : ℝ≥0∞) *
      ((ENNReal.ofReal D1 + ENNReal.ofReal β) * ENNReal.ofReal B +
        ∑ m ∈ S, ENNReal.ofReal (a m) * (ENNReal.ofReal (Db m) + ENNReal.ofReal β))))) =
    ENNReal.ofReal (c * (Cq * X * E) * (X ^ 3 * (4 * (4 * ((D1 + β) * B + ∑ m ∈ S, a m * (Db m + β)))))) := by
  have hs : ∑ m ∈ S, ENNReal.ofReal (a m) * (ENNReal.ofReal (Db m) + ENNReal.ofReal β) =
      ENNReal.ofReal (∑ m ∈ S, a m * (Db m + β)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun m hm => mul_nonneg (ha m hm) (add_nonneg (hDb m hm) hβ))]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [ENNReal.ofReal_mul (ha m hm), ENNReal.ofReal_add (hDb m hm) hβ]
  have hsum0 : 0 ≤ ∑ m ∈ S, a m * (Db m + β) :=
    Finset.sum_nonneg fun m hm => mul_nonneg (ha m hm) (add_nonneg (hDb m hm) hβ)
  have hin : (ENNReal.ofReal D1 + ENNReal.ofReal β) * ENNReal.ofReal B +
      ∑ m ∈ S, ENNReal.ofReal (a m) * (ENNReal.ofReal (Db m) + ENNReal.ofReal β) =
      ENNReal.ofReal ((D1 + β) * B + ∑ m ∈ S, a m * (Db m + β)) := by
    rw [hs, ENNReal.ofReal_add (mul_nonneg (add_nonneg hD1 hβ) hB) hsum0,
      ENNReal.ofReal_mul (add_nonneg hD1 hβ), ENNReal.ofReal_add hD1 hβ]
  have hin0 : 0 ≤ (D1 + β) * B + ∑ m ∈ S, a m * (Db m + β) :=
    add_nonneg (mul_nonneg (add_nonneg hD1 hβ) hB) hsum0
  have e1 : ENNReal.ofReal (X ^ 3) = ENNReal.ofReal X ^ 3 := ENNReal.ofReal_pow hX 3
  have e2 : (4 : ℝ≥0∞) * ((2 * 2 : ℝ≥0∞) * ENNReal.ofReal ((D1 + β) * B + ∑ m ∈ S, a m * (Db m + β))) =
      ENNReal.ofReal (4 * (4 * ((D1 + β) * B + ∑ m ∈ S, a m * (Db m + β)))) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    have h22' : (2 * 2 : ℝ≥0∞) = 4 := by norm_num
    rw [h22']
    simp
  rw [hin, e2, ← e1, ← ENNReal.ofReal_mul (pow_nonneg hX 3), ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul (mul_nonneg hc (mul_nonneg (mul_nonneg hCq hX) hE))]

end KineticRiesz.Impl.LaneC.PropGradientAux
