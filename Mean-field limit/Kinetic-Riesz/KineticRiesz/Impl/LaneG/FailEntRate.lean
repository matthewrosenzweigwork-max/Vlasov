module

public import KineticRiesz.Impl.LaneG.FailEntJensen

/-!
# th:failure (iv), node Fiv2 (part d4-6): the `s > 0` lower rate from the volume bound (lane F)

Source: sec:jointentropy, l.6447-6469: "the total volume of the central support is at most
`C^N M_N N^{-d(m-1)n/s}` ... `-log V - N log‖f°‖∞ ≤ H(Q°_N | (f°)^{⊗N})` ...
`= d(m-1)n/s log N - log M_N + o(N log N) = (m-1)/m (d/s - 1) N log N + o(N log N)`".

* `eventually_rate_le_neg_log`: for fixed `M, a > 0` and every `ε > 0`, eventually in `n`,
  `((m-1)/m (d/s-1) - ε) N log N ≤ -log ((N!/n!) M^N · 2 (a N^{-d(m-1)/s})^n)`, `N = m n`.
  This is the real-analysis step that turns `neg_log_le_klDiv_failLaw` into the lower half of I4-J+.
  `N!/n! = M_N (m!)^n` (PRD-40 upper bound on the count); the extra `n log m!` is `O(N)`.

UNCONDITIONAL. Proof-internal helper for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Filter Real
open scoped Nat

theorem eventually_rate_le_neg_log {m d : ℕ} (hm : 1 ≤ m) {s M a ε : ℝ} (hM : 0 < M)
    (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1) - ε) * (((m * n : ℕ) : ℝ) * log ((m * n : ℕ) : ℝ)) ≤
        -log ((((m * n) ! : ℕ) : ℝ) / (n ! : ℕ) * (M ^ (m * n) *
          (2 * (a * ((m * n : ℕ) : ℝ) ^ (-((d : ℝ) * ((m : ℝ) - 1) / s))) ^ n))) := by
  set C : ℝ := 1 + log m + log (m ! : ℝ) + |log M| + |log a| + log 2 with hC
  have hlogn : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogn.eventually_ge_atTop (C / ε), eventually_ge_atTop 1] with n hn hn1
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hN1 : (1 : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hmn
  have hnN : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set N : ℝ := ((m * n : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by linarith
  set e : ℝ := (d : ℝ) * ((m : ℝ) - 1) / s with he
  have hNpow : 0 < N ^ (-e) := rpow_pos_of_pos hN0 _
  have hF1 : (0 : ℝ) < (((m * n) ! : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hF2 : (0 : ℝ) < ((n ! : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hlogX : log ((((m * n) ! : ℕ) : ℝ) / (n ! : ℕ) * (M ^ (m * n) * (2 * (a * N ^ (-e)) ^ n))) =
      log (((m * n) ! : ℕ) : ℝ) - log ((n ! : ℕ) : ℝ) + N * log M +
        (log 2 + n * (log a - e * log N)) := by
    rw [log_mul (by positivity) (by positivity), log_div hF1.ne' hF2.ne',
      log_mul (by positivity) (by positivity), log_pow, log_mul (by norm_num) (by positivity),
      log_pow, log_mul ha.ne' hNpow.ne', log_rpow hN0, hN]
    push_cast
    ring
  rw [hlogX]
  have hrate := abs_entropy_rate_pos_sub_le (d := d) (s := s) (n := n) hm
  rw [abs_le] at hrate
  obtain ⟨hr1, -⟩ := hrate
  simp only [logPartCount] at hr1
  have hlm : 0 ≤ log (m ! : ℝ) :=
    log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m))
  have hlm' : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm)
  have hlogN : log (n : ℝ) ≤ log N := log_le_log hn0 hnN
  have hCe : C ≤ ε * log N := by
    have := (div_le_iff₀ hε).1 (hn.trans hlogN)
    linarith
  have h1 : (n : ℝ) * log (m ! : ℝ) ≤ N * log (m ! : ℝ) := mul_le_mul_of_nonneg_right hnN hlm
  have h2 : (n : ℝ) * log a ≤ N * |log a| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hn0.le).trans
      (mul_le_mul_of_nonneg_right hnN (abs_nonneg _))
  have h3 : N * log M ≤ N * |log M| := mul_le_mul_of_nonneg_left (le_abs_self _) hN0.le
  have h4 : log 2 ≤ N * log 2 := le_mul_of_one_le_left (log_nonneg (by norm_num)) hN1
  have h5 : C * N ≤ ε * log N * N := mul_le_mul_of_nonneg_right hCe hN0.le
  have h6 : (d : ℝ) * ((m : ℝ) - 1) * n / s * log N = n * (e * log N) := by
    rw [he]; ring
  rw [← hN] at hr1
  rw [h6] at hr1
  have hC' : C * N = N + log m * N + log (m ! : ℝ) * N + |log M| * N + |log a| * N + log 2 * N := by
    rw [hC]; ring
  have hexp : (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1) - ε) * (N * log N) =
      ((m : ℝ) - 1) / m * ((d : ℝ) / s - 1) * (N * log N) - ε * log N * N := by ring
  have hexp2 : (n : ℝ) * (log a - e * log N) = n * log a - n * (e * log N) := by ring
  rw [hexp, hexp2]
  linarith

end KineticRiesz.Impl.LaneG.FailEnt
