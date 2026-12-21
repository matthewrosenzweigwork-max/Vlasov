module

public import KineticRiesz.Impl.LaneG.I1C2LogInt

/-!
# I1-C2, node C2-7 (part 2): the scaled time on the tails (lane F)

Source l.5949-5952: at `u = u₀ + t√κ/r₀`, `h/N² ≤ |t| ≤ h`,
`2κ log|u| = p² + 2κ log(|t|√κ) + o(κ) = p² + O(κ log N)`.

Here, on `h/N ≤ |t| ≤ h` (the cut `h/N` suffices for the C¹ integration of part 4): eventually in `N`,
uniformly for `k ∈ K`, `|u - u₀| = |t|√κ/r₀ ≥ W` for any prescribed `W`, and
`|2κ log|u| - p²| ≤ (λ/N)((2H+3) log N + |log(λ/2)| + 2) → 0`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology MeasureTheory KineticRiesz KineticRiesz.LaneG

theorem abs_log_le_of_mem {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    |Real.log x| ≤ |Real.log a| + |Real.log b| := by
  have h1 : Real.log a ≤ Real.log x := Real.log_le_log ha hax
  have h2 : Real.log x ≤ Real.log b := Real.log_le_log (ha.trans_le hax) hxb
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)]
  · linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]

/-- The error rate `(λ/N)((2H+3) log N + D) → 0`. -/
theorem tendsto_log_rate (lam H D : ℝ) :
    Tendsto (fun N : ℕ => lam / N * ((2 * H + 3) * Real.log N + D)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h3 : Tendsto (fun x : ℝ => lam * ((2 * H + 3) * (Real.log x / x) + D * x⁻¹)) atTop
      (𝓝 (lam * ((2 * H + 3) * 0 + D * 0))) :=
    ((h1.const_mul _).add (h2.const_mul _)).const_mul _
  rw [show lam * ((2 * H + 3) * 0 + D * 0) = 0 by ring] at h3
  refine (h3.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp

/-- `|log(h√κ)|`-type bound: for `κ = λ/(2N)`, `|log(N^{-H} √κ / N^j)| ≤ (H + 1/2 + j) log N + |log(λ/2)|`. -/
theorem abs_log_window_le {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {N : ℕ} (hN : 1 ≤ N) (j : ℕ)
    (hj : j ≤ 1) :
    |Real.log ((N : ℝ) ^ (-H) * Real.sqrt (pairKappa 0 lam N) / (N : ℝ) ^ j)| ≤
      (2 * H + 3) / 2 * Real.log N + |Real.log (lam / 2)| := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hκe : pairKappa 0 lam N = lam / 2 / N := by rw [pairKappa_zero_eq]; ring
  have hκ : 0 < pairKappa 0 lam N := by rw [hκe]; positivity
  have e : Real.log ((N : ℝ) ^ (-H) * Real.sqrt (pairKappa 0 lam N) / (N : ℝ) ^ j) =
      -H * Real.log N + (Real.log (lam / 2) - Real.log N) / 2 - j * Real.log N := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hn, Real.log_sqrt hκ.le, hκe, Real.log_div (by positivity) hn.ne',
      Real.log_pow]
  rw [e]
  have hj' : (j : ℝ) ≤ 1 := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hjl : (j : ℝ) * Real.log N ≤ Real.log N := by nlinarith
  have hjl0 : 0 ≤ (j : ℝ) * Real.log N := mul_nonneg hj0 hlogN
  have hHl : 0 ≤ H * Real.log N := mul_nonneg hH.le hlogN
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (lam / 2)), abs_nonneg (Real.log (lam / 2))]
  · linarith [le_abs_self (Real.log (lam / 2)), abs_nonneg (Real.log (lam / 2))]

/-- Scalar core: with `w = |t|√κ/r₀ ≥ 2U + 2`, `|u₀| ≤ U`,
`|2κ log|u| - p²| ≤ 2κ (|log(|t|√κ)| + 2)`. -/
theorem two_kappa_log_scalar {κ u₀ t p U : ℝ} (hκ : 0 < κ) (hu₀ : |u₀| ≤ U)
    (hw : (2 * U + 2) * lr κ p ≤ |t| * Real.sqrt κ) :
    |2 * κ * Real.log |lu κ u₀ t p| - p ^ 2| ≤
      2 * κ * (|Real.log (|t| * Real.sqrt κ)| + 2) := by
  have hr : 0 < lr κ p := lr_pos κ p
  set r := lr κ p with hrdef
  set w := |t| * Real.sqrt κ / r with hwdef
  have hU0 : 0 ≤ U := (abs_nonneg _).trans hu₀
  have hw2 : 2 * U + 2 ≤ w := by rw [hwdef, le_div_iff₀ hr]; exact hw
  have hw0 : 0 < w := by linarith
  have htk : 0 < |t| * Real.sqrt κ := by
    have : 0 < (2 * U + 2) * r := by positivity
    linarith
  have hu : lu κ u₀ t p = u₀ + t * Real.sqrt κ / r := rfl
  have habs : |t * Real.sqrt κ / r| = w := by
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hr]
  set u := lu κ u₀ t p with hudef
  have hul : w - U ≤ |u| := by
    have := abs_sub_abs_le_abs_sub (t * Real.sqrt κ / r) (-u₀)
    rw [habs, abs_neg, sub_neg_eq_add, add_comm] at this
    rw [hu]; linarith
  have huu : |u| ≤ w + U := by
    rw [hu]; refine (abs_add_le _ _).trans ?_; rw [habs]; linarith
  have hupos : 0 < |u| := by linarith
  -- `|log(|u|/w)| ≤ 2`
  have hq1 : 1 / 2 ≤ |u| / w := by rw [le_div_iff₀ hw0]; linarith
  have hq2 : |u| / w ≤ 3 / 2 := by rw [div_le_iff₀ hw0]; linarith
  have hlq : |Real.log (|u| / w)| ≤ 2 := by
    refine (abs_log_le_of_mem (by norm_num) hq1 hq2).trans ?_
    have l1 : |Real.log (1 / 2 : ℝ)| ≤ 1 := by
      rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by norm_num))]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have l2 : |Real.log (3 / 2 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
    linarith
  -- `log w = log(|t|√κ) + p²/(2κ)`
  have hlw : Real.log w = Real.log (|t| * Real.sqrt κ) + p ^ 2 / (2 * κ) := by
    rw [hwdef, Real.log_div htk.ne' hr.ne', hrdef, lr, Real.log_exp]
    ring
  have hlu : Real.log |u| = Real.log w + Real.log (|u| / w) := by
    rw [Real.log_div hupos.ne' hw0.ne']; ring
  have e : 2 * κ * Real.log |u| - p ^ 2 =
      2 * κ * Real.log (|t| * Real.sqrt κ) + 2 * κ * Real.log (|u| / w) := by
    rw [hlu, hlw]; field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have a1 : |2 * κ * Real.log (|t| * Real.sqrt κ)| = 2 * κ * |Real.log (|t| * Real.sqrt κ)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * κ)]
  have a2 : |2 * κ * Real.log (|u| / w)| = 2 * κ * |Real.log (|u| / w)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * κ)]
  rw [a1, a2]
  have := mul_le_mul_of_nonneg_left hlq (by positivity : (0 : ℝ) ≤ 2 * κ)
  linarith

/-- Eventually, on `h/N ≤ |t| ≤ h`: `W r₀ ≤ |t|√κ` and `|2κ log|u| - p²| ≤ ε`, uniformly on `K`. -/
theorem u_asymp {d : ℕ} {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) {K : Set (PairParam d)}
    (hK : IsCompact K) (hdom : ∀ k ∈ K, IsPairParamDomain 0 k) {ε W : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ K, ∀ t : ℝ, (N : ℝ) ^ (-H) / N ≤ |t| → |t| ≤ (N : ℝ) ^ (-H) →
      W * lr (pairKappa 0 lam N) k.1 ≤ |t| * Real.sqrt (pairKappa 0 lam N) ∧
      |2 * pairKappa 0 lam N * Real.log |lu (pairKappa 0 lam N) k.2.2.2.2 t k.1| - k.1 ^ 2| ≤ ε := by
  obtain ⟨p₂, b₁, b₂, U, hp₂, hb₁, hU, hK'⟩ := compact_param_bounds hK hdom
  obtain ⟨p₁, hp₁, hK1⟩ := compact_p_lower hK hdom
  set W' := max W (2 * U + 2) with hW'
  have hW'0 : 0 < W' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hs2 : 0 < Real.sqrt (lam / 2) := Real.sqrt_pos.2 (by positivity)
  set η := Real.sqrt (lam / 2) / W' with hη
  have hη0 : 0 < η := by positivity
  set D := 2 * |Real.log (lam / 2)| + 2 with hD
  filter_upwards [eventually_exp_sqrt_le_mul (b := p₁ ^ 2 / lam) (H := H + 1) (by positivity) hη0,
    (tendsto_log_rate lam H D).eventually (gt_mem_nhds hε), eventually_ge_atTop 1]
    with N hsmall hrate hN1 k hk t ht1 ht2
  obtain ⟨hp, -, -, -, -, -⟩ := hdom k hk
  obtain ⟨hkp, hkb, hku⟩ := hK' k hk
  have hN0 : 0 < N := hN1
  have hn : (0 : ℝ) < N := by exact_mod_cast hN0
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hn
  have hκe : pairKappa 0 lam N = lam / (2 * N) := pairKappa_zero_eq lam N
  have hκ : 0 < pairKappa 0 lam N := pairKappa_pos hlam hN0
  set κ := pairKappa 0 lam N with hκdef
  set r := lr κ k.1 with hrdef
  have hr0 : 0 < r := lr_pos κ k.1
  set h := (N : ℝ) ^ (-H) with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos hn _
  have hsκ : Real.sqrt κ = Real.sqrt (lam / 2) / Real.sqrt N := by
    rw [hκe, show lam / (2 * (N : ℝ)) = lam / 2 / N by ring, Real.sqrt_div (by positivity)]
  have hrexp : r ≤ Real.exp (-(p₁ ^ 2 / lam) * N) := lr_le_exp hlam hN0 hp₁.le (hK1 k hk)
  have hpow : (N : ℝ) ^ (-(H + 1)) = h / N := by
    rw [show -(H + 1) = -H - 1 by ring, Real.rpow_sub hn, Real.rpow_one]
  have hrN : r * Real.sqrt N ≤ η * (h / N) := by
    rw [← hpow]; exact (mul_le_mul_of_nonneg_right hrexp hsN.le).trans hsmall
  -- (o1)
  have ho1 : W' * r ≤ |t| * Real.sqrt κ := by
    have a1 : W' * (r * Real.sqrt N) ≤ Real.sqrt (lam / 2) * (h / N) := by
      have := mul_le_mul_of_nonneg_left hrN hW'0.le
      have e : W' * (η * (h / N)) = Real.sqrt (lam / 2) * (h / N) := by rw [hη]; field_simp
      linarith
    have a2 : Real.sqrt (lam / 2) * (h / N) ≤ Real.sqrt (lam / 2) * |t| :=
      mul_le_mul_of_nonneg_left ht1 hs2.le
    rw [hsκ, ← mul_div_assoc, le_div_iff₀ hsN]
    linarith
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le) ho1, ?_⟩
  -- (o2)
  have hw2 : (2 * U + 2) * r ≤ |t| * Real.sqrt κ :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr0.le) ho1
  refine (two_kappa_log_scalar hκ hku hw2).trans ?_
  -- `|log(|t|√κ)|` on the window
  have htk0 : 0 < h * Real.sqrt κ / (N : ℝ) ^ 1 := by positivity
  have hlo : h * Real.sqrt κ / (N : ℝ) ^ 1 ≤ |t| * Real.sqrt κ := by
    rw [pow_one, show h * Real.sqrt κ / N = h / N * Real.sqrt κ by ring]
    exact mul_le_mul_of_nonneg_right ht1 (Real.sqrt_nonneg _)
  have hup : |t| * Real.sqrt κ ≤ h * Real.sqrt κ / (N : ℝ) ^ 0 := by
    rw [pow_zero, div_one]; exact mul_le_mul_of_nonneg_right ht2 (Real.sqrt_nonneg _)
  have hl := abs_log_le_of_mem htk0 hlo hup
  have b1 := abs_log_window_le hlam hH hN1 1 le_rfl
  have b0 := abs_log_window_le hlam hH hN1 0 (Nat.zero_le _)
  have hk2 : 2 * κ = lam / N := by rw [hκe]; field_simp
  rw [hk2]
  have hlN : 0 ≤ lam / N := by positivity
  have : |Real.log (|t| * Real.sqrt κ)| + 2 ≤ (2 * H + 3) * Real.log N + D := by
    rw [hD]; linarith
  calc lam / N * (|Real.log (|t| * Real.sqrt κ)| + 2) ≤ lam / N * ((2 * H + 3) * Real.log N + D) :=
        mul_le_mul_of_nonneg_left this hlN
    _ ≤ ε := hrate.le

end KineticRiesz.Impl.LaneG.I1C2
