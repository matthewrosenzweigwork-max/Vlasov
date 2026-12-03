import Mathlib

/-!
# Real-analysis core of the velocity-support bound

Glassey §4.5, (4.53)–(4.58) (supporting estimate `g_velocity_support`, partial). The source leaves two
steps unargued (recorded SOURCE_GAP): the bound on the initial piece `Q(T₁)` and the absorption
`Q ≤ A + B Q^{16/33} ln^{1/2} Q ⇒ Q ≤ C`. Following the owner's suggested route, the support
bound `Q* = Q(t₀)` is frozen over `[0, t₀]`, the interval is tiled backwards from `t₀` by windows
of length `h = (4 c₁)⁻¹ Q*^{-32/33}`, and the single remainder window `[0, ≤ h]` is paid for with
the crude field bound `c₁ Q*^{4/3}` ((4.27)), costing `c₁ Q*^{4/3} h = Q*^{4/11} / 4`.

* `le_of_window_increments`: telescoping over windows.
* `le_of_absorption`: `1 ≤ Q ≤ A + B Q^{16/33} √(ln Q) + D Q^{4/11} ⇒ Q ≤ 2A + (B √33 + D)²`.
* `velocity_support_bound_of_window_bounds`: the combination. Its two hypotheses are the per-window
  increments that the good/bad/ugly estimate (4.36)–(4.51) (with `Q*` frozen) and (4.27) must
  supply along characteristics; this lemma does NOT close `g_velocity_support` by itself.
-/

namespace TerminalFieldCoulomb.Glassey

open Real Set

/-- Telescoping over windows of length `h`, tiled backwards from the endpoint. -/
theorem le_of_window_increments {Q : ℝ → ℝ} {t₀ h a r : ℝ} (hh : 0 < h) (ha : 0 ≤ a)
    (hwin : ∀ t ∈ Icc h t₀, Q t ≤ Q (t - h) + a * h)
    (hrem : ∀ t ∈ Icc 0 t₀, t ≤ h → Q t ≤ Q 0 + r) :
    ∀ t ∈ Icc 0 t₀, Q t ≤ Q 0 + r + a * t := by
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 t₀, t ≤ (n + 1) * h → Q t ≤ Q 0 + r + a * t := by
    intro n
    induction n with
    | zero =>
      intro t ht hle
      have := hrem t ht (by simpa using hle)
      nlinarith [ht.1]
    | succ n ih =>
      intro t ht hle
      by_cases h1 : t ≤ (n + 1) * h
      · exact ih t ht h1
      · push Not at h1
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hth : h ≤ t := by nlinarith
        have h2 := hwin t ⟨hth, ht.2⟩
        have h3 := ih (t - h) ⟨by linarith, by linarith [ht.2]⟩ (by push_cast at hle; linarith)
        nlinarith
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (t / h)
  refine key n t ht ?_
  rw [div_le_iff₀ hh] at hn
  nlinarith

/-- **Absorption** (closes the recorded SOURCE_GAP in (4.58)). -/
theorem le_of_absorption {A B D Q : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hQ : 1 ≤ Q)
    (h : Q ≤ A + B * (Q ^ (16 / 33 : ℝ) * √(log Q)) + D * Q ^ (4 / 11 : ℝ)) :
    Q ≤ 2 * A + (B * √33 + D) ^ 2 := by
  have hQ0 : 0 < Q := by linarith
  set s := √Q with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg Q
  have hss : s ^ 2 = Q := Real.sq_sqrt hQ0.le
  have hsr : Q ^ (1 / 2 : ℝ) = s := by rw [hs, Real.sqrt_eq_rpow]
  -- `√(log Q) ≤ √33 · Q^{1/66}`
  have hlog : log Q ≤ 33 * Q ^ (1 / 33 : ℝ) := by
    have := Real.log_le_rpow_div hQ0.le (show (0 : ℝ) < 1 / 33 by norm_num)
    rw [div_div_eq_mul_div, div_one] at this
    linarith
  have hsqrt : √(log Q) ≤ √33 * Q ^ (1 / 66 : ℝ) := by
    calc √(log Q) ≤ √(33 * Q ^ (1 / 33 : ℝ)) := Real.sqrt_le_sqrt hlog
      _ = √33 * √(Q ^ (1 / 33 : ℝ)) := Real.sqrt_mul (by norm_num) _
      _ = √33 * Q ^ (1 / 66 : ℝ) := by
          rw [Real.sqrt_eq_rpow (Q ^ (1 / 33 : ℝ)), ← Real.rpow_mul hQ0.le]
          norm_num
  have h1 : Q ^ (16 / 33 : ℝ) * √(log Q) ≤ √33 * s := by
    calc Q ^ (16 / 33 : ℝ) * √(log Q) ≤ Q ^ (16 / 33 : ℝ) * (√33 * Q ^ (1 / 66 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = √33 * (Q ^ (16 / 33 : ℝ) * Q ^ (1 / 66 : ℝ)) := by ring
      _ = √33 * s := by rw [← Real.rpow_add hQ0, ← hsr]; norm_num
  have h2 : Q ^ (4 / 11 : ℝ) ≤ s := by
    rw [← hsr]; exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
  set B' := B * √33 + D with hB'
  have hB'0 : 0 ≤ B' := by positivity
  have h3 : Q ≤ A + B' * s := by
    calc Q ≤ A + B * (Q ^ (16 / 33 : ℝ) * √(log Q)) + D * Q ^ (4 / 11 : ℝ) := h
      _ ≤ A + B * (√33 * s) + D * s := by gcongr
      _ = A + B' * s := by rw [hB']; ring
  nlinarith [sq_nonneg (B' - s)]

/-- **Velocity-support bound from window increments** ((4.53)–(4.58), frozen-`Q*` route).
With `Q* = Q t₀ ≥ 1` and `h = (4 c₁)⁻¹ Q*^{-32/33}`: if every full window of length `h` inside
`[0, t₀]` increases `Q` by at most `c h Q*^{16/33} √(ln Q*)` and the initial piece `[0, ≤ h]`
by at most `c₁ Q*^{4/3} h`, then `Q t₀ ≤ 2 Q 0 + (c t₀ √33 + 1/4)²`. -/
theorem velocity_support_bound_of_window_bounds {Q : ℝ → ℝ} {t₀ c c₁ : ℝ} (ht₀ : 0 ≤ t₀)
    (hc : 0 ≤ c) (hc₁ : 0 < c₁) (hQ1 : 1 ≤ Q t₀)
    (hwin : ∀ t ∈ Icc ((4 * c₁)⁻¹ * Q t₀ ^ (-(32 / 33 : ℝ))) t₀,
      Q t ≤ Q (t - (4 * c₁)⁻¹ * Q t₀ ^ (-(32 / 33 : ℝ))) +
        c * ((4 * c₁)⁻¹ * Q t₀ ^ (-(32 / 33 : ℝ))) * (Q t₀ ^ (16 / 33 : ℝ) * √(log (Q t₀))))
    (hrem : ∀ t ∈ Icc 0 t₀, t ≤ (4 * c₁)⁻¹ * Q t₀ ^ (-(32 / 33 : ℝ)) →
      Q t ≤ Q 0 + c₁ * Q t₀ ^ (4 / 3 : ℝ) * ((4 * c₁)⁻¹ * Q t₀ ^ (-(32 / 33 : ℝ)))) :
    Q t₀ ≤ 2 * Q 0 + (c * t₀ * √33 + 1 / 4) ^ 2 := by
  set Qs := Q t₀ with hQs
  have hQs0 : 0 < Qs := by linarith
  set h := (4 * c₁)⁻¹ * Qs ^ (-(32 / 33 : ℝ)) with hh
  have hh0 : 0 < h := by positivity
  have ha : 0 ≤ Qs ^ (16 / 33 : ℝ) * √(log Qs) := by positivity
  have hr : c₁ * Qs ^ (4 / 3 : ℝ) * h = 1 / 4 * Qs ^ (4 / 11 : ℝ) := by
    rw [hh]
    have : Qs ^ (4 / 3 : ℝ) * Qs ^ (-(32 / 33 : ℝ)) = Qs ^ (4 / 11 : ℝ) := by
      rw [← Real.rpow_add hQs0]; norm_num
    field_simp
    exact this
  have htel := le_of_window_increments hh0 (mul_nonneg hc ha)
    (fun t ht => by have := hwin t ht; linarith) hrem t₀ ⟨ht₀, le_rfl⟩
  rw [hr] at htel
  have := le_of_absorption (A := Q 0) (B := c * t₀) (D := 1 / 4) (Q := Qs)
    (mul_nonneg hc ht₀) (by norm_num) hQ1 (by nlinarith)
  calc Qs ≤ 2 * Q 0 + (c * t₀ * √33 + 1 / 4) ^ 2 := this

end TerminalFieldCoulomb.Glassey
