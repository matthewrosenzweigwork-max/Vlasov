module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.OrderClosed

/-!
# th:round, node TR7: parameters and rates (source l.6927-6944)

`h = N^{-a}`, `B = N^{-c}` with `1/d < b < (1-a)/(d-1) < c < 1/s`, `ℓ = N^{-1/s}`, `σ = min(1,s)`,
`A_N, L_N` of sec:many, `E_N = h A_N + (ℓ/h)^σ (1 + log N)` (eq:resolution). The requirements
`h E_N = o(B)`, `h² L_N = o(1)`, `E_N = o(1)`, `N h B^{d-1} = o(1)`, `N B^s → ∞` polynomially reduce to
negativity of finitely many exponents of `N` (`round_exponents`, by continuity at `a = c = 1/d` along
`c = (1-a)/(d-1) + (1/d - a)`), and `N^e (1 + log N)^k → 0` for `e < 0`
(`tendsto_nat_rpow_mul_one_add_log_pow`). Consumers: TR9-TR24. Unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

open Filter Topology Set Asymptotics

/-- TR7 (rates): `x^e (1 + log x)^k → 0` for `e < 0`. -/
theorem tendsto_rpow_mul_one_add_log_pow {e : ℝ} (he : e < 0) (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ e * (1 + Real.log x) ^ k) atTop (𝓝 0) := by
  have h1 : (fun x : ℝ => (1 + Real.log x) ^ k) =O[atTop] fun x => Real.log x ^ k := by
    refine IsBigO.pow ?_ k
    refine IsBigO.of_bound 2 ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  have h2 : (fun x : ℝ => Real.log x ^ k) =o[atTop] fun x => x ^ (-e) := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (k : ℝ) (neg_pos.2 he)
  refine (h1.trans_isLittleO h2).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_neg hx.le, div_inv_eq_mul, mul_comm]

/-- TR7 (rates), along `N → ∞` in `ℕ`. -/
theorem tendsto_nat_rpow_mul_one_add_log_pow {e : ℝ} (he : e < 0) (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ e * (1 + Real.log N) ^ k) atTop (𝓝 0) :=
  (tendsto_rpow_mul_one_add_log_pow he k).comp tendsto_natCast_atTop_atTop

/-- TR7 (parameters, l.6927-6944): for `d ≥ 2`, `0 < s < d` there is `a₀ < 1/d` such that for every
`a ∈ (a₀, 1/d)` some `c ∈ ((1-a)/(d-1), 1/s)` makes every `N`-exponent of the proof negative, with
`h = N^{-a}`, `B = N^{-c}`, `ℓ = N^{-1/s}`, `σ = min 1 s`, `A_N, L_N` of sec:many and `E_N` of
eq:resolution:
`h²/B`, `h² B^{d-s-1}/B`, `h² N^{-1} B^{-s-1}/B` (so `h² A_N / B` and `h² L_N`), `h (ℓ/h)^σ / B`
(so `h E_N = o(B)`), `h`, `h B^{d-s-1}`, `h N^{-1} B^{-s-1}`, `(ℓ/h)^σ` (so `E_N = o(1)`),
`N h B^{d-1}`; and `N B^s = N^{1-cs}` with `1 - cs > 0`; `h = o(B)` (`a < c`); and for every
`b ∈ (1/d, (1-a)/(d-1))`, `a + (d-1) b < 1` and `b < c`. -/
theorem round_exponents {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < d) :
    ∃ a₀ < 1 / (d : ℝ), ∀ a ∈ Ioo a₀ (1 / (d : ℝ)), ∃ c : ℝ,
      (1 - a) / ((d : ℝ) - 1) < c ∧ c < 1 / s ∧ 0 < a ∧ a < c ∧
      c - 2 * a < 0 ∧ c * (s + 2 - d) - 2 * a < 0 ∧ c * (s + 2) - 2 * a - 1 < 0 ∧
      c - a * (1 - min 1 s) - min 1 s / s < 0 ∧
      -a < 0 ∧ -a - c * (d - s - 1) < 0 ∧ c * (s + 1) - a - 1 < 0 ∧
      min 1 s * (a - 1 / s) < 0 ∧
      1 - a - c * (d - 1) < 0 ∧ 0 < 1 - c * s ∧
      ∀ b ∈ Ioo (1 / (d : ℝ)) ((1 - a) / ((d : ℝ) - 1)), a + ((d : ℝ) - 1) * b < 1 ∧ b < c := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  set σ := min 1 s with hσ
  have hσ0 : 0 < σ := lt_min one_pos hs0
  set x₀ : ℝ := 1 / d with hx₀
  have hx0 : 0 < x₀ := by positivity
  have hxd : x₀ * d = 1 := by rw [hx₀]; field_simp
  have hinv : x₀ < 1 / s := one_div_lt_one_div_of_lt hs0 hsd
  have hxs : x₀ * s < 1 := by nlinarith [mul_lt_mul_of_pos_left hsd hx0]
  have hσs : σ / s = σ * (1 / s) := by ring
  let c : ℝ → ℝ := fun a => (1 - a) / ((d : ℝ) - 1) + (x₀ - a)
  have hc0 : c x₀ = x₀ := by
    simp only [c, sub_self, add_zero]
    rw [div_eq_iff hd1.ne']
    nlinarith
  have hcc : Continuous c := by fun_prop
  have key : ∀ᶠ a in 𝓝 x₀, c a < 1 / s ∧ c a - 2 * a < 0 ∧ c a * (s + 2 - d) - 2 * a < 0 ∧
      c a * (s + 2) - 2 * a - 1 < 0 ∧ c a - a * (1 - σ) - σ / s < 0 ∧
      -a - c a * (d - s - 1) < 0 ∧ c a * (s + 1) - a - 1 < 0 ∧ σ * (a - 1 / s) < 0 ∧
      0 < 1 - c a * s := by
    have ev : ∀ F : ℝ → ℝ, Continuous F → F x₀ < 0 → ∀ᶠ a in 𝓝 x₀, F a < 0 := fun F hF h =>
      hF.continuousAt.eventually_lt continuousAt_const h
    refine (hcc.continuousAt.eventually_lt continuousAt_const (by rw [hc0]; exact hinv)).and
      ((ev (fun a => c a - 2 * a) (by fun_prop) ?_).and
      ((ev (fun a => c a * (s + 2 - d) - 2 * a) (by fun_prop) ?_).and
      ((ev (fun a => c a * (s + 2) - 2 * a - 1) (by fun_prop) ?_).and
      ((ev (fun a => c a - a * (1 - σ) - σ / s) (by fun_prop) ?_).and
      ((ev (fun a => -a - c a * (d - s - 1)) (by fun_prop) ?_).and
      ((ev (fun a => c a * (s + 1) - a - 1) (by fun_prop) ?_).and
      ((ev (fun a => σ * (a - 1 / s)) (by fun_prop) ?_).and
      (by
        have := ev (fun a => c a * s - 1) (by fun_prop) (by simp only [hc0]; linarith)
        filter_upwards [this] with a ha
        linarith))))))))
    all_goals try simp only [hc0]
    · linarith
    · nlinarith
    · nlinarith
    · rw [hσs]; nlinarith [mul_lt_mul_of_pos_left hinv hσ0]
    · nlinarith
    · nlinarith
    · nlinarith [mul_lt_mul_of_pos_left hinv hσ0]
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨max (x₀ - ε) 0, max_lt (by linarith) hx0, fun a ha => ?_⟩
  have ha0 : 0 < a := lt_of_le_of_lt (le_max_right _ _) ha.1
  have hdist : dist a x₀ < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_left (x₀ - ε) 0, ha.1, ha.2]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hP hdist
  have hq : x₀ < (1 - a) / ((d : ℝ) - 1) := by
    rw [lt_div_iff₀ hd1]; nlinarith [ha.2]
  have hlt : (1 - a) / ((d : ℝ) - 1) < c a := by simp only [c]; linarith [ha.2]
  have hlt' : 1 - a < c a * ((d : ℝ) - 1) := (div_lt_iff₀ hd1).1 hlt
  refine ⟨c a, hlt, h1, ha0, by linarith [ha.2], h2, h3, h4, h5, by linarith, h6, h7, h8,
    by linarith, h9, fun b hb => ⟨?_, by linarith [hb.2]⟩⟩
  have := (lt_div_iff₀ hd1).1 hb.2
  nlinarith

end KineticRiesz.Impl.LaneG.Round
