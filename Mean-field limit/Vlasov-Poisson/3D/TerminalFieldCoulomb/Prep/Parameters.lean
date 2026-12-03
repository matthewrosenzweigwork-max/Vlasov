import Mathlib

/-!
# Parameters of Section 2 (graph nodes `prep_parameters`, `prep_R_bound`)

Source: `the manuscript`, eq:pars and eq:budget (the corresponding source passage), with `Γ_N`, `ν_N` exactly as in
the frozen roots.

* `gammaN N ν = min (log (1/ν)) (log (N^(2/3) ν))` (the frozen window exponent);
* `a = max {N^(-1/3), ν}`, `m = log (2/a)`, `q = max {4, ⌈m⌉}`, `R = exp (Γ_N/100)`,
  `b(s) = R a m³ exp (A s √m)`.
-/

namespace TerminalFieldCoulomb.Prep

open Filter Topology

/-- `Γ_N = min {log (1/ν_N), log (N^(2/3) ν_N)}`, written for a single value `ν = ν_N`. -/
noncomputable def gammaN (N : ℕ) (ν : ℝ) : ℝ :=
  min (Real.log (1 / ν)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν))

/-- `a = max {N^(-1/3), ν}`. -/
noncomputable def aParam (N : ℕ) (ν : ℝ) : ℝ := max ((N : ℝ) ^ (-(1 / 3 : ℝ))) ν

/-- `m = log (2/a)`. -/
noncomputable def mParam (N : ℕ) (ν : ℝ) : ℝ := Real.log (2 / aParam N ν)

/-- `q = max {4, ⌈m⌉}`. -/
noncomputable def qParam (N : ℕ) (ν : ℝ) : ℕ := max 4 ⌈mParam N ν⌉₊

/-- `R = exp (Γ_N / 100)`. -/
noncomputable def RParam (N : ℕ) (ν : ℝ) : ℝ := Real.exp (gammaN N ν / 100)

/-- `b(s) = R a m³ exp (A s √m)`. -/
noncomputable def bParam (A : ℝ) (N : ℕ) (ν : ℝ) (s : ℝ) : ℝ :=
  RParam N ν * aParam N ν * mParam N ν ^ 3 * Real.exp (A * s * Real.sqrt (mParam N ν))

section Exact

variable {N : ℕ} {ν : ℝ}

theorem rpow_two_thirds_eq (hN : 1 ≤ N) :
    (N : ℝ) ^ (2 / 3 : ℝ) = Real.exp (2 * Real.log N / 3) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.rpow_def_of_pos hN']
  congr 1; ring

theorem rpow_neg_third_eq (hN : 1 ≤ N) :
    (N : ℝ) ^ (-(1 / 3 : ℝ)) = Real.exp (-Real.log N / 3) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.rpow_def_of_pos hN']
  congr 1; ring

theorem log_rpow_two_thirds_mul (hN : 1 ≤ N) (hν : 0 < ν) :
    Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν) = 2 * Real.log N / 3 + Real.log ν := by
  rw [rpow_two_thirds_eq hN, Real.log_mul (Real.exp_pos _).ne' hν.ne', Real.log_exp]

theorem gammaN_eq (hN : 1 ≤ N) (hν : 0 < ν) :
    gammaN N ν = min (-Real.log ν) (2 * Real.log N / 3 + Real.log ν) := by
  unfold gammaN
  rw [log_rpow_two_thirds_mul hN hν, one_div, Real.log_inv]

theorem aParam_eq (hN : 1 ≤ N) (hν : 0 < ν) :
    aParam N ν = Real.exp (max (-Real.log N / 3) (Real.log ν)) := by
  unfold aParam
  rw [rpow_neg_third_eq hN, ← Real.exp_log hν, Real.log_exp]
  rcases le_total (-Real.log N / 3) (Real.log ν) with h | h
  · rw [max_eq_right h, max_eq_right (Real.exp_le_exp.2 h)]
  · rw [max_eq_left h, max_eq_left (Real.exp_le_exp.2 h)]

theorem aParam_pos (hN : 1 ≤ N) (hν : 0 < ν) : 0 < aParam N ν := by
  rw [aParam_eq hN hν]; exact Real.exp_pos _

/-- **`prep_R_bound`, first clause**: `a² / ν = e^{-Γ_N}`. -/
theorem aParam_sq_div (hN : 1 ≤ N) (hν : 0 < ν) :
    aParam N ν ^ 2 / ν = Real.exp (-gammaN N ν) := by
  rw [aParam_eq hN hν, gammaN_eq hN hν]
  have e1 : Real.exp (max (-Real.log N / 3) (Real.log ν)) ^ 2 / ν =
      Real.exp (2 * max (-Real.log N / 3) (Real.log ν) - Real.log ν) := by
    rw [Real.exp_sub, Real.exp_log hν, ← Real.exp_nat_mul]
    push_cast; ring_nf
  rw [e1]
  congr 1
  rcases le_total (-Real.log N / 3) (Real.log ν) with h | h
  · rw [max_eq_right h, min_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_right (by linarith)]
    ring

/-- `Γ_N ≤ (log N)/3`, since the two numbers in the minimum sum to `(2/3) log N`. -/
theorem gammaN_le (hN : 1 ≤ N) (hν : 0 < ν) : gammaN N ν ≤ Real.log N / 3 := by
  rw [gammaN_eq hN hν]
  have := min_le_left (-Real.log ν) (2 * Real.log N / 3 + Real.log ν)
  have := min_le_right (-Real.log ν) (2 * Real.log N / 3 + Real.log ν)
  linarith

/-- **`prep_R_bound`, second clause**: `R = exp (Γ_N/100) ≤ N^(1/300)`. -/
theorem RParam_le_rpow (hN : 1 ≤ N) (hν : 0 < ν) :
    RParam N ν ≤ (N : ℝ) ^ (1 / 300 : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold RParam
  rw [Real.rpow_def_of_pos hN']
  refine Real.exp_le_exp.2 ?_
  have := gammaN_le hN hν
  linarith

/-- **`prep_R_bound`** (`SOURCE_CONCLUSION`): for `N ≥ 1` and `ν > 0`,
`a² / ν = e^{-Γ_N}` and `R = exp (Γ_N/100) ≤ N^(1/300)`. -/
theorem prep_R_bound (hN : 1 ≤ N) (hν : 0 < ν) :
    aParam N ν ^ 2 / ν = Real.exp (-gammaN N ν) ∧
      RParam N ν = Real.exp (gammaN N ν / 100) ∧ RParam N ν ≤ (N : ℝ) ^ (1 / 300 : ℝ) :=
  ⟨aParam_sq_div hN hν, rfl, RParam_le_rpow hN hν⟩

end Exact

/-- Real-variable decay lemma behind `eq:budget`. -/
theorem master_aux (n : ℕ) (α β c r₀ : ℝ) (hc : 0 < c)
    (hαβ : β < α * c) (hr₀ : 0 ≤ r₀) :
    Tendsto (fun Θ : ℝ => (r₀ + Real.sqrt Θ + Θ / c) ^ (2 * n) *
      Real.exp (-α * Θ + β * (r₀ + Real.sqrt Θ + Θ / c))) atTop (𝓝 0) := by
  set δ : ℝ := α - β / c with hδ
  have hδpos : 0 < δ := by
    have : β / c < α := by rw [div_lt_iff₀ hc]; linarith
    linarith
  set C₁ : ℝ := r₀ + 1 + 1 / c with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set K : ℝ := C₁ ^ (2 * n) * Real.exp (β * r₀ + β ^ 2 / (2 * δ)) with hK
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * n : ℕ) : ℝ) (δ / 2)
    (by positivity)).const_mul K
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Θ hΘ
    positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Θ hΘ
  have hΘ0 : 0 ≤ Θ := by linarith
  have hs : Real.sqrt Θ ≤ Θ := by
    calc Real.sqrt Θ ≤ Real.sqrt Θ * Real.sqrt Θ := by
          have : 1 ≤ Real.sqrt Θ := by rw [Real.le_sqrt' one_pos]; simpa using hΘ
          nlinarith [Real.sqrt_nonneg Θ]
      _ = Θ := Real.mul_self_sqrt hΘ0
  have hX : r₀ + Real.sqrt Θ + Θ / c ≤ C₁ * Θ := by
    have : r₀ ≤ r₀ * Θ := by nlinarith
    calc r₀ + Real.sqrt Θ + Θ / c ≤ r₀ * Θ + Θ + Θ * (1 / c) := by
          rw [div_eq_mul_one_div]; linarith
      _ = C₁ * Θ := by rw [hC₁]; ring
  have hX0 : 0 ≤ r₀ + Real.sqrt Θ + Θ / c := by positivity
  have hpow : (r₀ + Real.sqrt Θ + Θ / c) ^ (2 * n) ≤ C₁ ^ (2 * n) * Θ ^ (2 * n) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hX0 hX _
  have hexp : -α * Θ + β * (r₀ + Real.sqrt Θ + Θ / c) ≤
      β * r₀ + β ^ 2 / (2 * δ) + -(δ / 2) * Θ := by
    have h1 : β * Real.sqrt Θ ≤ δ / 2 * Θ + β ^ 2 / (2 * δ) := by
      have hsq : Real.sqrt Θ ^ 2 = Θ := Real.sq_sqrt hΘ0
      have : 0 ≤ (δ / 2) * (Real.sqrt Θ - β / δ) ^ 2 := by positivity
      have e : (δ / 2) * (Real.sqrt Θ - β / δ) ^ 2 =
          δ / 2 * Real.sqrt Θ ^ 2 - β * Real.sqrt Θ + β ^ 2 / (2 * δ) := by
        field_simp; ring
      rw [hsq] at e; linarith
    have e2 : β * (Θ / c) = (α - δ) * Θ := by rw [hδ]; field_simp; ring
    nlinarith
  calc (r₀ + Real.sqrt Θ + Θ / c) ^ (2 * n) *
        Real.exp (-α * Θ + β * (r₀ + Real.sqrt Θ + Θ / c))
      ≤ (C₁ ^ (2 * n) * Θ ^ (2 * n)) *
        Real.exp (β * r₀ + β ^ 2 / (2 * δ) + -(δ / 2) * Θ) := by
        gcongr
    _ = K * (Θ ^ ((2 * n : ℕ) : ℝ) * Real.exp (-(δ / 2) * Θ)) := by
        rw [Real.exp_add, Real.rpow_natCast, hK]; ring

section Budget

variable {N : ℕ} {ν : ℝ}

theorem sqrt_add_le_add_sqrt' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

theorem mParam_eq (hN : 1 ≤ N) (hν : 0 < ν) :
    mParam N ν = Real.log 2 + min (Real.log N / 3) (-Real.log ν) := by
  unfold mParam
  have ha := aParam_pos hN hν
  rw [Real.log_div (by norm_num) ha.ne', aParam_eq hN hν, Real.log_exp, sub_eq_add_neg]
  congr 1
  rcases le_total (-Real.log N / 3) (Real.log ν) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]; ring

theorem mParam_le_qParam : mParam N ν ≤ (qParam N ν : ℝ) := by
  unfold qParam
  calc mParam N ν ≤ (⌈mParam N ν⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem qParam_le (hm : 1 ≤ mParam N ν) : (qParam N ν : ℝ) ≤ 5 * mParam N ν := by
  unfold qParam
  have h1 : (⌈mParam N ν⌉₊ : ℝ) ≤ mParam N ν + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  push_cast [Nat.cast_max]
  refine max_le (by linarith) (by linarith)

theorem four_le_qParam : (4 : ℝ) ≤ qParam N ν := by
  unfold qParam
  exact_mod_cast le_max_left _ _

/-- The unified size bound `√m ≤ √log 2 + √Θ + Θ/c`, `Θ = min (log (1/ν)) (c √log N)`. -/
theorem sqrt_mParam_le {c : ℝ} (hc : 0 < c) (hN : 1 ≤ N) (hν : 0 < ν) (hν1 : ν < 1) :
    Real.sqrt (mParam N ν) ≤ Real.sqrt (Real.log 2) +
      Real.sqrt (min (-Real.log ν) (c * Real.sqrt (Real.log N))) +
      min (-Real.log ν) (c * Real.sqrt (Real.log N)) / c := by
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hlam : 0 ≤ -Real.log ν := by linarith [Real.log_neg hν hν1]
  have hs := Real.sq_sqrt hL
  have hs0 := Real.sqrt_nonneg (Real.log N)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [mParam_eq hN hν]
  rcases le_total (-Real.log ν) (c * Real.sqrt (Real.log N)) with h | h
  · rw [min_eq_left h]
    have : Real.log 2 + min (Real.log N / 3) (-Real.log ν) ≤ Real.log 2 + -Real.log ν :=
      by linarith [min_le_right (Real.log N / 3) (-Real.log ν)]
    refine (Real.sqrt_le_sqrt this).trans ((sqrt_add_le_add_sqrt' hlog2 hlam).trans ?_)
    have : 0 ≤ -Real.log ν / c := by positivity
    linarith
  · rw [min_eq_right h]
    have h2 : Real.log 2 + min (Real.log N / 3) (-Real.log ν) ≤ Real.log 2 + Real.sqrt (Real.log N) ^ 2 := by
      rw [hs]; linarith [min_le_left (Real.log N / 3) (-Real.log ν)]
    have e : c * Real.sqrt (Real.log N) / c = Real.sqrt (Real.log N) := by field_simp
    refine (Real.sqrt_le_sqrt h2).trans ((sqrt_add_le_add_sqrt' hlog2 (sq_nonneg _)).trans ?_)
    rw [Real.sqrt_sq hs0, e]
    have : 0 ≤ Real.sqrt (c * Real.sqrt (Real.log N)) := Real.sqrt_nonneg _
    linarith

end Budget

section PerN

variable {N : ℕ} {ν : ℝ}

theorem bParam_sq (A s : ℝ) :
    bParam A N ν s ^ 2 = Real.exp (gammaN N ν / 50) * aParam N ν ^ 2 * mParam N ν ^ 6 *
      Real.exp (2 * (A * s * Real.sqrt (mParam N ν))) := by
  unfold bParam RParam
  rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← pow_mul]
  push_cast
  ring_nf

/-- Per-`N` form of the first limit in `eq:budget`. -/
theorem budget1_le {A T Θ X : ℝ} (hN : 1 ≤ N) (hν : 0 < ν) (hm : 1 ≤ mParam N ν)
    (hΘ : Θ ≤ gammaN N ν) (hX : Real.sqrt (mParam N ν) ≤ X) :
    (qParam N ν : ℝ) * bParam A N ν T ^ 2 / ν ≤
      5 * (X ^ (2 * 7) * Real.exp (-(49 / 50) * Θ + 2 * |A * T| * X)) := by
  have hm0 : 0 < mParam N ν := by linarith
  have hr0 := Real.sqrt_nonneg (mParam N ν)
  have hq := qParam_le (N := N) (ν := ν) hm
  have e1 : (qParam N ν : ℝ) * bParam A N ν T ^ 2 / ν =
      (qParam N ν : ℝ) * mParam N ν ^ 6 *
        Real.exp (gammaN N ν / 50 + 2 * (A * T * Real.sqrt (mParam N ν)) - gammaN N ν) := by
    have ha : aParam N ν ^ 2 = ν * Real.exp (-gammaN N ν) := by
      rw [← aParam_sq_div hN hν]; field_simp
    rw [bParam_sq, ha, Real.exp_sub, Real.exp_add, Real.exp_neg]
    field_simp
  rw [e1]
  have hm6 : mParam N ν ^ 6 ≤ mParam N ν ^ 6 := le_rfl
  have hATr : A * T * Real.sqrt (mParam N ν) ≤ |A * T| * X :=
    calc A * T * Real.sqrt (mParam N ν) ≤ |A * T| * Real.sqrt (mParam N ν) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hr0
      _ ≤ |A * T| * X := mul_le_mul_of_nonneg_left hX (abs_nonneg _)
  have hexp : gammaN N ν / 50 + 2 * (A * T * Real.sqrt (mParam N ν)) - gammaN N ν ≤
      -(49 / 50) * Θ + 2 * |A * T| * X := by
    nlinarith
  have hmX : mParam N ν ^ 7 ≤ X ^ (2 * 7) := by
    have : mParam N ν = Real.sqrt (mParam N ν) ^ 2 := (Real.sq_sqrt hm0.le).symm
    calc mParam N ν ^ 7 = (Real.sqrt (mParam N ν) ^ 2) ^ 7 := by rw [← this]
      _ = Real.sqrt (mParam N ν) ^ (2 * 7) := by rw [← pow_mul]
      _ ≤ X ^ (2 * 7) := pow_le_pow_left₀ hr0 hX _
  calc (qParam N ν : ℝ) * mParam N ν ^ 6 *
        Real.exp (gammaN N ν / 50 + 2 * (A * T * Real.sqrt (mParam N ν)) - gammaN N ν)
      ≤ (5 * mParam N ν) * mParam N ν ^ 6 * Real.exp (-(49 / 50) * Θ + 2 * |A * T| * X) := by
        gcongr
    _ = 5 * (mParam N ν ^ 7 * Real.exp (-(49 / 50) * Θ + 2 * |A * T| * X)) := by ring
    _ ≤ 5 * (X ^ (2 * 7) * Real.exp (-(49 / 50) * Θ + 2 * |A * T| * X)) := by gcongr

/-- Per-`N` form of the second limit in `eq:budget`. -/
theorem budget2_le {Θ X : ℝ} (hN : 1 ≤ N) (hν : 0 < ν) (hm : 1 ≤ mParam N ν) (hΘ0 : 0 ≤ Θ)
    (hΘ : Θ ≤ gammaN N ν) (hX : Real.sqrt (mParam N ν) ≤ X) :
    (qParam N ν : ℝ) * aParam N ν ^ 2 * (1 + 2 * RParam N ν) ^ 16 / ν ≤
      5 * 3 ^ 16 * (X ^ (2 * 1) * Real.exp (-(21 / 25) * Θ + 0 * X)) := by
  have hm0 : 0 < mParam N ν := by linarith
  have hr0 := Real.sqrt_nonneg (mParam N ν)
  have hq := qParam_le (N := N) (ν := ν) hm
  have hR1 : 1 ≤ RParam N ν := by
    unfold RParam; exact Real.one_le_exp (by linarith)
  have hR3 : 1 + 2 * RParam N ν ≤ 3 * RParam N ν := by linarith
  have hR16 : (1 + 2 * RParam N ν) ^ 16 ≤ 3 ^ 16 * Real.exp (gammaN N ν * (16 / 100)) := by
    calc (1 + 2 * RParam N ν) ^ 16 ≤ (3 * RParam N ν) ^ 16 :=
          pow_le_pow_left₀ (by positivity) hR3 _
      _ = 3 ^ 16 * Real.exp (gammaN N ν * (16 / 100)) := by
          rw [mul_pow]; unfold RParam; rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have e1 : (qParam N ν : ℝ) * aParam N ν ^ 2 * (1 + 2 * RParam N ν) ^ 16 / ν =
      (qParam N ν : ℝ) * (1 + 2 * RParam N ν) ^ 16 * Real.exp (-gammaN N ν) := by
    rw [← aParam_sq_div hN hν]; field_simp
  rw [e1]
  have hmX : mParam N ν ≤ X ^ (2 * 1) := by
    have : mParam N ν = Real.sqrt (mParam N ν) ^ 2 := (Real.sq_sqrt hm0.le).symm
    calc mParam N ν = Real.sqrt (mParam N ν) ^ (2 * 1) := by rw [mul_one]; exact this
      _ ≤ X ^ (2 * 1) := pow_le_pow_left₀ hr0 hX _
  have hexp : gammaN N ν * (16 / 100) + -gammaN N ν ≤ -(21 / 25) * Θ + 0 * X := by
    nlinarith
  calc (qParam N ν : ℝ) * (1 + 2 * RParam N ν) ^ 16 * Real.exp (-gammaN N ν)
      ≤ (5 * mParam N ν) * (3 ^ 16 * Real.exp (gammaN N ν * (16 / 100))) *
          Real.exp (-gammaN N ν) := by gcongr
    _ = 5 * 3 ^ 16 * (mParam N ν * Real.exp (gammaN N ν * (16 / 100) + -gammaN N ν)) := by
        rw [Real.exp_add]; ring
    _ ≤ 5 * 3 ^ 16 * (X ^ (2 * 1) * Real.exp (-(21 / 25) * Θ + 0 * X)) := by
        have hX0 : 0 ≤ X := hr0.trans hX
        gcongr

end PerN

section Main

/-- **`prep_parameters`** (the corresponding source passage), the budget `eq:budget` and the auxiliary smallness facts.

Quantifier order as in the source: for the fixed `A` (and `T`) there is `C_T` (here
`C_T = 3 |A T|`, depending only on `A` and `T`; the datum `f₀` enters only through `A`), such that
for every `ν_N > 0`, `ν_N → 0` with `liminf log (N^(2/3) ν_N)/√log N > C_T` (written as the frozen
roots write it: some `c > C_T` eventually below the ratio), all of the following hold for all large
`N`: the three conditions of `eq:budget` (two limits and the eventual bound `a^(-3/q) ≤ e³`),
`0 < a < 1`, `a ≤ 2/e` (so `m ≥ 1` and `|d| a⁻² = 1/m ≤ 1` for `d = ±a²/m`), `ν ≤ 1`, `q ≥ 4`. -/
theorem prep_parameters (A T : ℝ) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.sqrt (Real.log N)) →
      Tendsto (fun N : ℕ => (qParam N (ν N) : ℝ) * bParam A N (ν N) T ^ 2 / ν N)
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => (qParam N (ν N) : ℝ) * aParam N (ν N) ^ 2 *
        (1 + 2 * RParam N (ν N)) ^ 16 / ν N) atTop (𝓝 0) ∧
      (∀ᶠ N : ℕ in atTop, aParam N (ν N) ^ (-3 / (qParam N (ν N) : ℝ)) ≤ Real.exp 3) ∧
      (∀ᶠ N : ℕ in atTop, 0 < aParam N (ν N) ∧ aParam N (ν N) < 1 ∧
        aParam N (ν N) ≤ 2 / Real.exp 1 ∧ ν N ≤ 1 ∧ 1 ≤ mParam N (ν N) ∧
        (4 : ℝ) ≤ qParam N (ν N)) := by
  refine ⟨3 * |A * T|, by positivity, ?_⟩
  intro ν hpos hν0 ⟨c, hc, hwin⟩
  have hK : 0 ≤ |A * T| := abs_nonneg _
  have hc0 : 0 < c := by linarith
  -- basic eventualities
  have hN3 : ∀ᶠ N : ℕ in atTop, 3 ≤ N := eventually_ge_atTop 3
  have hν1 : ∀ᶠ N : ℕ in atTop, ν N < 1 := hν0.eventually (Iio_mem_nhds one_pos)
  have hνpos : ∀ᶠ N : ℕ in atTop, 0 < ν N := by
    filter_upwards [hN3] with N hN using hpos N (by omega)
  have hlam : Tendsto (fun N : ℕ => -Real.log (ν N)) atTop atTop := by
    have h1 : Tendsto ν atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hν0, hνpos⟩
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  have hL : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun N : ℕ => c * Real.sqrt (Real.log N)) atTop atTop :=
    Tendsto.const_mul_atTop hc0 (Real.tendsto_sqrt_atTop.comp hL)
  set Θ : ℕ → ℝ := fun N => min (-Real.log (ν N)) (c * Real.sqrt (Real.log N)) with hΘdef
  have hΘ : Tendsto Θ atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_atTop.1 hlam) b, (tendsto_atTop.1 hs) b] with N h1 h2
    exact le_min h1 h2
  have hΘ0 : ∀ᶠ N : ℕ in atTop, 0 ≤ Θ N := (tendsto_atTop.1 hΘ) 0
  have hΘΓ : ∀ᶠ N : ℕ in atTop, Θ N ≤ gammaN N (ν N) := by
    filter_upwards [hwin, hN3, hνpos] with N h hN hν
    have hLpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hsq : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.2 hLpos
    have h' : c * Real.sqrt (Real.log N) < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) :=
      (lt_div_iff₀ hsq).1 h
    unfold gammaN
    rw [one_div, Real.log_inv]
    exact min_le_min le_rfl h'.le
  have hm1 : ∀ᶠ N : ℕ in atTop, 1 ≤ mParam N (ν N) := by
    filter_upwards [hN3, hνpos, (tendsto_atTop.1 hlam) 1, (tendsto_atTop.1 hL) 3] with N hN hν h1 h2
    rw [mParam_eq (by omega) hν]
    have : 1 ≤ min (Real.log N / 3) (-Real.log (ν N)) := le_min (by linarith) h1
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    linarith
  have hX : ∀ᶠ N : ℕ in atTop, Real.sqrt (mParam N (ν N)) ≤
      Real.sqrt (Real.log 2) + Real.sqrt (Θ N) + Θ N / c := by
    filter_upwards [hN3, hνpos, hν1] with N hN hν hν'
    exact sqrt_mParam_le hc0 (by omega) hν hν'
  have hr₀ : 0 ≤ Real.sqrt (Real.log 2) := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- first limit
    have hlim := ((master_aux 7 (49 / 50) (2 * |A * T|) c (Real.sqrt (Real.log 2)) hc0
      (by linarith) hr₀).comp hΘ).const_mul 5
    rw [mul_zero] at hlim
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hνpos] with N hν
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hν.le
    · filter_upwards [hN3, hνpos, hm1, hΘΓ, hX] with N hN hν hm hΓ hX'
      exact budget1_le (by omega) hν hm hΓ hX'
  · -- second limit
    have hlim := ((master_aux 1 (21 / 25) 0 c (Real.sqrt (Real.log 2)) hc0
      (by linarith) hr₀).comp hΘ).const_mul (5 * 3 ^ 16)
    rw [mul_zero] at hlim
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hνpos] with N hν
      refine div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_) hν.le
      exact pow_nonneg (by unfold RParam; positivity) _
    · filter_upwards [hN3, hνpos, hm1, hΘ0, hΘΓ, hX] with N hN hν hm hΘ0' hΓ hX'
      exact budget2_le (by omega) hν hm hΘ0' hΓ hX'
  · -- a^{-3/q} ≤ e^3
    filter_upwards [hN3, hνpos, hν1, hm1] with N hN hν hν' hm
    have hLpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have ha := aParam_pos (N := N) (ν := ν N) (by omega) hν
    have ha1 : aParam N (ν N) < 1 := by
      rw [aParam_eq (by omega) hν]
      have : max (-Real.log N / 3) (Real.log (ν N)) < 0 :=
        max_lt (by linarith) (Real.log_neg hν hν')
      calc Real.exp (max (-Real.log N / 3) (Real.log (ν N))) < Real.exp 0 := Real.exp_lt_exp.2 this
        _ = 1 := Real.exp_zero
    have hq0 : 0 < (qParam N (ν N) : ℝ) := lt_of_lt_of_le (by norm_num) four_le_qParam
    have hlogneg : 0 ≤ -Real.log (aParam N (ν N)) := by linarith [Real.log_neg ha ha1]
    have hmq := mParam_le_qParam (N := N) (ν := ν N)
    have hm' : -Real.log (aParam N (ν N)) ≤ (qParam N (ν N) : ℝ) := by
      have : mParam N (ν N) = Real.log 2 - Real.log (aParam N (ν N)) := by
        unfold mParam; rw [Real.log_div (by norm_num) ha.ne']
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      linarith
    rw [Real.rpow_def_of_pos ha]
    refine Real.exp_le_exp.2 ?_
    have : -Real.log (aParam N (ν N)) / (qParam N (ν N) : ℝ) ≤ 1 := by
      rw [div_le_one hq0]; exact hm'
    calc Real.log (aParam N (ν N)) * (-3 / (qParam N (ν N) : ℝ))
        = 3 * (-Real.log (aParam N (ν N)) / (qParam N (ν N) : ℝ)) := by ring
      _ ≤ 3 * 1 := by gcongr
      _ = 3 := by norm_num
  · -- the basic smallness facts
    filter_upwards [hN3, hνpos, hν1, hm1] with N hN hν hν' hm
    have hLpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have ha := aParam_pos (N := N) (ν := ν N) (by omega) hν
    have ha1 : aParam N (ν N) < 1 := by
      rw [aParam_eq (by omega) hν]
      have : max (-Real.log N / 3) (Real.log (ν N)) < 0 :=
        max_lt (by linarith) (Real.log_neg hν hν')
      calc Real.exp (max (-Real.log N / 3) (Real.log (ν N))) < Real.exp 0 := Real.exp_lt_exp.2 this
        _ = 1 := Real.exp_zero
    refine ⟨ha, ha1, ?_, hν'.le, hm, four_le_qParam⟩
    have h2a : Real.exp 1 ≤ 2 / aParam N (ν N) := by
      have : (1 : ℝ) ≤ Real.log (2 / aParam N (ν N)) := hm
      exact (Real.le_log_iff_exp_le (by positivity)).1 this
    rw [le_div_iff₀ (Real.exp_pos 1)]
    rw [le_div_iff₀ ha] at h2a
    linarith

end Main

section Consequences

variable {N : ℕ} {ν : ℝ}

theorem mParam_nonneg (hN : 1 ≤ N) (hν : 0 < ν) (hν1 : ν ≤ 1) : 0 ≤ mParam N ν := by
  rw [mParam_eq hN hν]
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hl : 0 ≤ -Real.log ν := by linarith [Real.log_nonpos hν.le hν1]
  have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have : 0 ≤ min (Real.log N / 3) (-Real.log ν) := le_min (by linarith) hl
  linarith

theorem bParam_nonneg (A s : ℝ) (hN : 1 ≤ N) (hν : 0 < ν) (hν1 : ν ≤ 1) : 0 ≤ bParam A N ν s := by
  have := aParam_pos hN hν
  have := mParam_nonneg hN hν hν1
  unfold bParam RParam
  positivity

theorem bParam_mono {A : ℝ} (hA : 0 ≤ A) {s s' : ℝ} (h : s ≤ s') (hN : 1 ≤ N) (hν : 0 < ν)
    (hν1 : ν ≤ 1) : bParam A N ν s ≤ bParam A N ν s' := by
  have ha := aParam_pos hN hν
  have hm := mParam_nonneg hN hν hν1
  unfold bParam
  have hR : 0 < RParam N ν := by unfold RParam; positivity
  gcongr

/-- Consequences of the first limit of `eq:budget` (source: "It implies the first limit and hence
`b(T) → 0`", and the hypothesis `q sup_{s ≤ T} b(s)²/ν ≤ 1` of Lemma `lem:comparison`, discharged
in the source by `prep_parameters`); for `A ≥ 0` the supremum over `s ∈ [0, T]` is at `s = T`. -/
theorem budget_consequences (A T : ℝ) (hA : 0 ≤ A) {ν : ℕ → ℝ} (hpos : ∀ N, 1 ≤ N → 0 < ν N)
    (hν0 : Tendsto ν atTop (𝓝 0))
    (hlim1 : Tendsto (fun N : ℕ => (qParam N (ν N) : ℝ) * bParam A N (ν N) T ^ 2 / ν N)
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => bParam A N (ν N) T) atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        (qParam N (ν N) : ℝ) * bParam A N (ν N) s ^ 2 / ν N ≤ 1 := by
  have hN1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have hν1 : ∀ᶠ N : ℕ in atTop, ν N < 1 := hν0.eventually (Iio_mem_nhds one_pos)
  have hle1 : ∀ᶠ N : ℕ in atTop, (qParam N (ν N) : ℝ) * bParam A N (ν N) T ^ 2 / ν N ≤ 1 :=
    hlim1.eventually (Iic_mem_nhds one_pos)
  constructor
  · have hprod : Tendsto (fun N : ℕ => ν N *
        ((qParam N (ν N) : ℝ) * bParam A N (ν N) T ^ 2 / ν N)) atTop (𝓝 0) := by
      simpa using hν0.mul hlim1
    have hsq : Tendsto (fun N : ℕ => Real.sqrt (ν N *
        ((qParam N (ν N) : ℝ) * bParam A N (ν N) T ^ 2 / ν N))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hprod
      rwa [Real.sqrt_zero] at this
    refine squeeze_zero' ?_ ?_ hsq
    · filter_upwards [hN1, hν1] with N hN hν
      exact bParam_nonneg A T hN (hpos N hN) hν.le
    · filter_upwards [hN1, hν1] with N hN hν
      have hp := hpos N hN
      have hb := bParam_nonneg A T hN hp hν.le
      have h4 := four_le_qParam (N := N) (ν := ν N)
      refine Real.le_sqrt_of_sq_le ?_
      have : ν N * ((qParam N (ν N) : ℝ) * bParam A N (ν N) T ^ 2 / ν N) =
          (qParam N (ν N) : ℝ) * bParam A N (ν N) T ^ 2 := by field_simp
      rw [this]
      nlinarith [sq_nonneg (bParam A N (ν N) T)]
  · filter_upwards [hN1, hν1, hle1] with N hN hν hle s hs
    have hp := hpos N hN
    have h1 := bParam_nonneg A s hN hp hν.le
    have h2 := bParam_mono hA hs.2 hN hp hν.le
    have hq0 : (0 : ℝ) ≤ qParam N (ν N) := Nat.cast_nonneg _
    calc (qParam N (ν N) : ℝ) * bParam A N (ν N) s ^ 2 / ν N
        ≤ (qParam N (ν N) : ℝ) * bParam A N (ν N) T ^ 2 / ν N := by
          gcongr
      _ ≤ 1 := hle


/-- The use of `a ≤ 2/e` in the source: for `d = ± a²/m` one has `|d| a⁻² = 1/m ≤ 1`
(`m = log (2/a) ≥ 1`). -/
theorem abs_d_mul_inv_sq_le {N : ℕ} {ν d : ℝ} (hN : 1 ≤ N) (hν : 0 < ν)
    (ha2 : aParam N ν ≤ 2 / Real.exp 1)
    (hd : d = aParam N ν ^ 2 / mParam N ν ∨ d = -(aParam N ν ^ 2 / mParam N ν)) :
    |d| * (aParam N ν ^ 2)⁻¹ = 1 / mParam N ν ∧ |d| * (aParam N ν ^ 2)⁻¹ ≤ 1 := by
  have ha := aParam_pos hN hν
  have hm : 1 ≤ mParam N ν := by
    unfold mParam
    have h : Real.exp 1 ≤ 2 / aParam N ν := by
      rw [le_div_iff₀ ha]
      have := (le_div_iff₀ (Real.exp_pos 1)).1 ha2
      linarith
    exact (Real.le_log_iff_exp_le (by positivity)).2 h
  have hm0 : 0 < mParam N ν := by linarith
  have hd' : |d| = aParam N ν ^ 2 / mParam N ν := by
    rcases hd with h | h <;> rw [h]
    · exact abs_of_nonneg (by positivity)
    · rw [abs_neg]; exact abs_of_nonneg (by positivity)
  have e : |d| * (aParam N ν ^ 2)⁻¹ = 1 / mParam N ν := by
    rw [hd']; field_simp
  refine ⟨e, ?_⟩
  rw [e, div_le_one hm0]; exact hm

end Consequences

end TerminalFieldCoulomb.Prep
