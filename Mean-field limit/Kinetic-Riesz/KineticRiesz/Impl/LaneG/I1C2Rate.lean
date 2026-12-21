module

public import KineticRiesz.Impl.LaneG.I1C2Asymp

/-!
# I1-C2, node C2-7 (part 5): the `κ log(2 log|u|)` correction (lane F)

`log R = log|u| + ½ log(2 log|u|) + log(ratio)`, so the speed limit `√κ|Y'| → p` (eq:tails, velocity)
needs `κ log(2 log|u|) → 0`. With `X = 2κ log|u|` near `p²`, `κ log(2 log|u|) = κ log X - κ log κ`, and
`κ |log κ| → 0` for `κ = λ/(2N)`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology MeasureTheory KineticRiesz KineticRiesz.LaneG

/-- `|κ log(2 log u)| ≤ κ(|log κ| + |log(p²/2)| + |log(3p²/2)|)` when `|2κ log u - p²| ≤ p²/2`. -/
theorem kappa_loglog_le {κ u p : ℝ} (hκ : 0 < κ) (hu1 : 1 < u) (hp : 0 < p)
    (hX : |2 * κ * Real.log u - p ^ 2| ≤ p ^ 2 / 2) :
    |κ * Real.log (2 * Real.log u)| ≤
      κ * (|Real.log κ| + (|Real.log (p ^ 2 / 2)| + |Real.log (3 * p ^ 2 / 2)|)) := by
  have hlog : 0 < Real.log u := Real.log_pos hu1
  set X := 2 * κ * Real.log u with hXdef
  have hX0 : 0 < X := by positivity
  have hlo : p ^ 2 / 2 ≤ X := by have := (abs_le.1 hX).1; linarith
  have hhi : X ≤ 3 * p ^ 2 / 2 := by have := (abs_le.1 hX).2; linarith
  have e : 2 * Real.log u = X / κ := by rw [hXdef]; field_simp
  rw [e, Real.log_div hX0.ne' hκ.ne', abs_mul, abs_of_pos hκ]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  have h1 := abs_log_le_of_mem (by positivity) hlo hhi
  have h2 := abs_sub (Real.log X) (Real.log κ)
  linarith

/-- `κ|log κ| ≤ (λ/N)(log N + |log(λ/2)|)` for `κ = λ/(2N)`, `N ≥ 1`. -/
theorem kappa_abs_log_le {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) :
    pairKappa 0 lam N * |Real.log (pairKappa 0 lam N)| ≤
      lam / N * (Real.log N + |Real.log (lam / 2)|) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hκe : pairKappa 0 lam N = lam / 2 / N := by rw [pairKappa_zero_eq]; ring
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
  rw [hκe, Real.log_div (by positivity) hN0.ne']
  have h1 : |Real.log (lam / 2) - Real.log N| ≤ Real.log N + |Real.log (lam / 2)| := by
    have := abs_sub (Real.log (lam / 2)) (Real.log N)
    rw [abs_of_nonneg hlN] at this; linarith
  have h2 : lam / 2 / N ≤ lam / N := by
    apply div_le_div_of_nonneg_right _ hN0.le; linarith
  calc lam / 2 / N * |Real.log (lam / 2) - Real.log N|
      ≤ lam / 2 / N * (Real.log N + |Real.log (lam / 2)|) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ lam / N * (Real.log N + |Real.log (lam / 2)|) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)

/-- `κ |log κ| → 0` along `κ = λ/(2N)`. -/
theorem tendsto_kappa_abs_log {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun N : ℕ => pairKappa 0 lam N * |Real.log (pairKappa 0 lam N)|) atTop (𝓝 0) := by
  have hT := tendsto_log_rate lam (-1) |Real.log (lam / 2)|
  have hT' : Tendsto (fun N : ℕ => lam / N * (Real.log N + |Real.log (lam / 2)|)) atTop (𝓝 0) := by
    refine hT.congr' (Eventually.of_forall fun N => ?_)
    simp only; ring_nf
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ hT'
  · have hκ0 : 0 ≤ pairKappa 0 lam N := by rw [pairKappa_zero_eq]; positivity
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact kappa_abs_log_le hlam hN

end KineticRiesz.Impl.LaneG.I1C2
