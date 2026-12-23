module

public import KineticRiesz.Impl.LaneG.I1C2Dir
public import KineticRiesz.Impl.LaneG.I1C2Asymp

/-!
# I1-C2, node C2-7 (part 3): scalar tail limits (lane F)

Source l.5949-5952 (`2κ log|u| = p² + O(κ log N)`, `|y(t)|/|t| = (r₀|u|/|t|)√(2 log|u|)(1+o(1)) = p + o(1)`) and
l.5960-5963 (`∂_p y'(t) = (p/√κ)(u-u₀) Y/|Y|² → n₊`).

With `X = 2κ log|u|`, `ρ = R/(|u|√(2 log|u|))` (G's staged ratio limit) and `q = u/(u-u₀)`:
* position over time: `t⁻¹ r₀ Y(u) = (√κ/(u-u₀)) Y(u) = √X ρ q · Y/|Y|`;
* `p`-derivative of the velocity: `(p/√κ)(u-u₀) Y/|Y|² = (p/√X)(1/(ρq)) · Y/|Y|`.

Author F; reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.I1C2

open Set Filter Topology MeasureTheory KineticRiesz KineticRiesz.LaneG

theorem abs_sqrt_sub_le {X p : ℝ} (hX : 0 ≤ X) (hp : 0 < p) :
    |Real.sqrt X - p| ≤ |X - p ^ 2| / p := by
  have hs := Real.sqrt_nonneg X
  have hss := Real.sq_sqrt hX
  rw [le_div_iff₀ hp]
  have e : X - p ^ 2 = (Real.sqrt X - p) * (Real.sqrt X + p) := by
    nth_rw 1 [← hss]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt X + p)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

theorem abs_mul3_sub_le {a ρ q p e₁ e₂ e₃ : ℝ} (hp : 0 ≤ p) (h1 : |a - p| ≤ e₁)
    (h2 : |ρ - 1| ≤ e₂) (h3 : |q - 1| ≤ e₃) (he₂ : e₂ ≤ 1) (he₃ : e₃ ≤ 1) :
    |a * ρ * q - p| ≤ 4 * e₁ + 2 * p * (e₂ + e₃) := by
  have hρ : |ρ| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub ρ 1; rw [abs_one] at this; linarith
  have hq : |q| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub q 1; rw [abs_one] at this; linarith
  have e : a * ρ * q - p = (a - p) * (ρ * q) + p * ((ρ - 1) * q + (q - 1)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (a - p), abs_mul p, abs_of_nonneg hp]
  have t1 : |a - p| * |ρ * q| ≤ e₁ * 4 := by
    rw [abs_mul]
    exact mul_le_mul h1 (by nlinarith [abs_nonneg ρ, abs_nonneg q]) (by positivity)
      ((abs_nonneg _).trans h1)
  have t2 : |(ρ - 1) * q + (q - 1)| ≤ 2 * e₂ + e₃ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul h2 hq (abs_nonneg _) ((abs_nonneg _).trans h2)
    linarith
  have t3 := mul_le_mul_of_nonneg_left t2 hp
  have he₃0 : 0 ≤ e₃ := (abs_nonneg _).trans h3
  have he₂0 : 0 ≤ e₂ := (abs_nonneg _).trans h2
  have := mul_nonneg hp he₃0
  linarith

/-- `t⁻¹ r₀ Y(u) = (√κ/(u-u₀)) Y(u)`. -/
theorem tinv_lpos_eq (Y : ℝ → ℂ) {κ u₀ t p : ℝ} (hκ : 0 < κ) (ht : t ≠ 0) :
    ((t⁻¹ : ℝ) : ℂ) * lpos Y κ u₀ t p =
      ((Real.sqrt κ / (lu κ u₀ t p - u₀) : ℝ) : ℂ) * Y (lu κ u₀ t p) := by
  have hs : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  have hr : lr κ p ≠ 0 := (lr_pos κ p).ne'
  have e : Real.sqrt κ / (lu κ u₀ t p - u₀) = t⁻¹ * lr κ p := by
    rw [lu, add_sub_cancel_left]; field_simp
  rw [e, lpos]; push_cast; ring

/-- Position over time, forward tail: `‖(√κ/(u-u₀)) Y(u) - p e^{iθ}‖` is small. -/
theorem pos_tail_core {b : ℝ} {Y Y' : ℝ → ℂ} (h : PairAngle.IsLogPair 1 1 b Y Y')
    {u u₀ κ p e₁ e₂ e₃ : ℝ} (hκ : 0 < κ) (hp : 0 < p) (hu1 : 1 < u) (hpos : 0 < u - u₀)
    (hX : |2 * κ * Real.log u - p ^ 2| ≤ e₁)
    (hρ : |‖Y u‖ / (u * Real.sqrt (2 * Real.log u)) - 1| ≤ e₂)
    (hq : |u / (u - u₀) - 1| ≤ e₃) (he₂ : e₂ ≤ 1) (he₃ : e₃ ≤ 1) :
    ‖((Real.sqrt κ / (u - u₀) : ℝ) : ℂ) * Y u -
        (p : ℂ) * Complex.exp (Complex.I * (pairTheta 0 b : ℂ))‖ ≤
      4 * (e₁ / p) + 2 * p * (e₂ + e₃) +
        p * ‖Y u * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (Complex.I * (pairTheta 0 b : ℂ))‖ := by
  set R := ‖Y u‖ with hR
  have hR0 : 0 < R := norm_pos_iff.2 (h.ne u)
  have hlog : 0 < Real.log u := Real.log_pos hu1
  have hL : 0 < Real.sqrt (2 * Real.log u) := Real.sqrt_pos.2 (by positivity)
  have hu0 : 0 < u := by linarith
  set a := Real.sqrt (2 * κ * Real.log u) with ha
  set ρ := R / (u * Real.sqrt (2 * Real.log u)) with hρdef
  set q := u / (u - u₀) with hqdef
  have hm : Real.sqrt κ / (u - u₀) * R = a * ρ * q := by
    rw [ha, hρdef, hqdef, show 2 * κ * Real.log u = κ * (2 * Real.log u) by ring,
      Real.sqrt_mul hκ.le]
    field_simp
  have h1 : |a - p| ≤ e₁ / p := by
    refine (abs_sqrt_sub_le (by positivity) hp).trans ?_
    exact div_le_div_of_nonneg_right hX hp.le
  have hcore := abs_mul3_sub_le hp.le h1 hρ hq he₂ he₃
  set e := Y u * ((R : ℂ))⁻¹ with hedef
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hY : Y u = (R : ℂ) * e := by
    rw [hedef, mul_left_comm, mul_inv_cancel₀ hRc, mul_one]
  have he1 : ‖e‖ = 1 := by
    rw [hedef, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    exact mul_inv_cancel₀ hR0.ne'
  clear_value e
  have ex : ((Real.sqrt κ / (u - u₀) : ℝ) : ℂ) * Y u -
      (p : ℂ) * Complex.exp (Complex.I * (pairTheta 0 b : ℂ)) =
      ((a * ρ * q - p : ℝ) : ℂ) * e + (p : ℂ) * (e - Complex.exp (Complex.I * (pairTheta 0 b : ℂ))) := by
    rw [hY, ← hm]; push_cast; ring
  rw [ex]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, he1, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hp]
  linarith

/-- `p`-derivative of the velocity, forward tail: `‖(p/√κ)(u-u₀) Y/|Y|² - e^{iθ}‖` is small. -/
theorem velD_tail_core {b : ℝ} {Y Y' : ℝ → ℂ} (h : PairAngle.IsLogPair 1 1 b Y Y')
    {u u₀ κ p e₁ e₂ e₃ : ℝ} (hκ : 0 < κ) (hp : 0 < p) (hu1 : 1 < u) (hpos : 0 < u - u₀)
    (hX : |2 * κ * Real.log u - p ^ 2| ≤ e₁)
    (hρ : |‖Y u‖ / (u * Real.sqrt (2 * Real.log u)) - 1| ≤ e₂)
    (hq : |u / (u - u₀) - 1| ≤ e₃) (he₂ : e₂ ≤ 1) (he₃ : e₃ ≤ 1)
    (hsmall : 4 * (e₁ / p) + 2 * p * (e₂ + e₃) ≤ p / 2) :
    ‖((Real.sqrt κ * (p / κ) * (u - u₀) : ℝ) : ℂ) * logField 1 (Y u) -
        Complex.exp (Complex.I * (pairTheta 0 b : ℂ))‖ ≤
      2 * (4 * (e₁ / p) + 2 * p * (e₂ + e₃)) / p +
        ‖Y u * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (Complex.I * (pairTheta 0 b : ℂ))‖ := by
  set R := ‖Y u‖ with hR
  have hR0 : 0 < R := norm_pos_iff.2 (h.ne u)
  have hlog : 0 < Real.log u := Real.log_pos hu1
  have hL : 0 < Real.sqrt (2 * Real.log u) := Real.sqrt_pos.2 (by positivity)
  have hu0 : 0 < u := by linarith
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  set a := Real.sqrt (2 * κ * Real.log u) with ha
  set ρ := R / (u * Real.sqrt (2 * Real.log u)) with hρdef
  set q := u / (u - u₀) with hqdef
  have hm : Real.sqrt κ / (u - u₀) * R = a * ρ * q := by
    rw [ha, hρdef, hqdef, show 2 * κ * Real.log u = κ * (2 * Real.log u) by ring,
      Real.sqrt_mul hκ.le]
    field_simp
  have h1 : |a - p| ≤ e₁ / p := by
    refine (abs_sqrt_sub_le (by positivity) hp).trans ?_
    exact div_le_div_of_nonneg_right hX hp.le
  have hcore := abs_mul3_sub_le hp.le h1 hρ hq he₂ he₃
  set m := a * ρ * q with hmdef
  have hmp : p / 2 ≤ m := by
    have := (abs_le.1 hcore).1; linarith
  have hm0 : 0 < m := by linarith
  -- the scalar factor is `p/m`
  have hfac : Real.sqrt κ * (p / κ) * (u - u₀) * R⁻¹ = p / m := by
    have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
    have hpk : p / κ = p / (Real.sqrt κ * Real.sqrt κ) := by rw [hsq]
    have hne : u - u₀ ≠ 0 := hpos.ne'
    rw [hpk, ← hm]
    field_simp
  have hfm : |p / m - 1| ≤ 2 * (4 * (e₁ / p) + 2 * p * (e₂ + e₃)) / p := by
    rw [show p / m - 1 = (p - m) / m by field_simp, abs_div, abs_of_pos hm0, abs_sub_comm,
      div_le_div_iff₀ hm0 hp]
    have h2 := mul_le_mul_of_nonneg_left hcore hp.le
    nlinarith [abs_nonneg (m - p)]
  set e := Y u * ((R : ℂ))⁻¹ with hedef
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have he1 : ‖e‖ = 1 := by
    rw [hedef, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    exact mul_inv_cancel₀ hR0.ne'
  have hlf : logField 1 (Y u) = ((R⁻¹ : ℝ) : ℂ) * e := by
    rw [logField, hedef, ← hR]; push_cast; field_simp
  clear_value e
  have ex : ((Real.sqrt κ * (p / κ) * (u - u₀) : ℝ) : ℂ) * logField 1 (Y u) -
      Complex.exp (Complex.I * (pairTheta 0 b : ℂ)) =
      ((p / m - 1 : ℝ) : ℂ) * e + (e - Complex.exp (Complex.I * (pairTheta 0 b : ℂ))) := by
    rw [hlf, ← hfac]; push_cast; ring
  rw [ex]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, he1, mul_one, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- Velocity, forward tail: `‖√κ Y'(u) - p e^{iθ}‖ ≤ 2√κ b/R + (κb² + e₁)/p + p |Y/|Y| - e^{iθ}|`
when `|2κ log R - p²| ≤ e₁`. -/
theorem vel_tail_core {b : ℝ} {Y Y' : ℝ → ℂ} (h : PairAngle.IsLogPair 1 1 b Y Y')
    {u κ p e₁ : ℝ} (hκ : 0 < κ) (hp : 0 < p) (hu : 0 ≤ u)
    (hX : |2 * κ * Real.log ‖Y u‖ - p ^ 2| ≤ e₁) :
    ‖((Real.sqrt κ : ℝ) : ℂ) * Y' u - (p : ℂ) * Complex.exp (Complex.I * (pairTheta 0 b : ℂ))‖ ≤
      Real.sqrt κ * (2 * b / ‖Y u‖) + (κ * b ^ 2 + e₁) / p +
        p * ‖Y u * ((‖Y u‖ : ℂ))⁻¹ - Complex.exp (Complex.I * (pairTheta 0 b : ℂ))‖ := by
  have hs0 : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg _
  set e := Y u * ((‖Y u‖ : ℂ))⁻¹ with hedef
  have hR0 : 0 < ‖Y u‖ := norm_pos_iff.2 (h.ne u)
  have he1 : ‖e‖ = 1 := by
    rw [hedef, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    exact mul_inv_cancel₀ hR0.ne'
  have hv := vel_sub_dir_pos h hu
  rw [← hedef] at hv
  clear_value e
  -- speed
  have hsp := PairAngle.IsLogPair.speed_sq h u
  have hspeed : |Real.sqrt κ * ‖Y' u‖ - p| ≤ (κ * b ^ 2 + e₁) / p := by
    have e2 : Real.sqrt κ * ‖Y' u‖ = Real.sqrt (κ * b ^ 2 + 2 * κ * Real.log ‖Y u‖) := by
      rw [← Real.sqrt_sq (norm_nonneg (Y' u)), ← Real.sqrt_mul hκ.le, hsp]; ring_nf
    have hnn : 0 ≤ κ * b ^ 2 + 2 * κ * Real.log ‖Y u‖ := by
      have : 0 ≤ κ * ‖Y' u‖ ^ 2 := by positivity
      rw [hsp] at this; linarith
    rw [e2]
    refine (abs_sqrt_sub_le hnn hp).trans (div_le_div_of_nonneg_right ?_ hp.le)
    have hkb : 0 ≤ κ * b ^ 2 := by positivity
    rw [show κ * b ^ 2 + 2 * κ * Real.log ‖Y u‖ - p ^ 2 =
      κ * b ^ 2 + (2 * κ * Real.log ‖Y u‖ - p ^ 2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hkb]; linarith
  have ex : ((Real.sqrt κ : ℝ) : ℂ) * Y' u - (p : ℂ) * Complex.exp (Complex.I * (pairTheta 0 b : ℂ)) =
      ((Real.sqrt κ : ℝ) : ℂ) * (Y' u - (‖Y' u‖ : ℂ) * e) +
        ((Real.sqrt κ * ‖Y' u‖ - p : ℝ) : ℂ) * e +
          (p : ℂ) * (e - Complex.exp (Complex.I * (pairTheta 0 b : ℂ))) := by
    push_cast; ring
  rw [ex]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_mul, norm_mul, norm_mul, he1, mul_one, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs0,
    abs_of_pos hp]
  have := mul_le_mul_of_nonneg_left hv hs0
  linarith

/-- `log R` versus `log u` through the ratio: `|2κ log R - 2κ log u| ≤ κ |log(2 log u)| + 4κ`
when `|ρ - 1| ≤ 1/2`, `ρ = R/(u√(2 log u))`. -/
theorem two_kappa_logR_le {R u κ : ℝ} (hκ : 0 < κ) (hu1 : 1 < u) (hR : 0 < R)
    (hρ : |R / (u * Real.sqrt (2 * Real.log u)) - 1| ≤ 1 / 2) :
    |2 * κ * Real.log R - 2 * κ * Real.log u| ≤ κ * |Real.log (2 * Real.log u)| + 4 * κ := by
  have hlog : 0 < Real.log u := Real.log_pos hu1
  have hL : 0 < Real.sqrt (2 * Real.log u) := Real.sqrt_pos.2 (by positivity)
  have hu0 : 0 < u := by linarith
  set ρ := R / (u * Real.sqrt (2 * Real.log u)) with hρdef
  have hρ1 : 1 / 2 ≤ ρ := by have := (abs_le.1 hρ).1; linarith
  have hρ2 : ρ ≤ 3 / 2 := by have := (abs_le.1 hρ).2; linarith
  have hρ0 : 0 < ρ := by linarith
  have hRe : R = u * Real.sqrt (2 * Real.log u) * ρ := by rw [hρdef]; field_simp
  have hlR : Real.log R = Real.log u + Real.log (2 * Real.log u) / 2 + Real.log ρ := by
    rw [hRe, Real.log_mul (by positivity) hρ0.ne', Real.log_mul hu0.ne' hL.ne',
      Real.log_sqrt (by positivity)]
  have hlρ : |Real.log ρ| ≤ 2 := by
    refine (abs_log_le_of_mem (by norm_num) hρ1 hρ2).trans ?_
    have l4 : |Real.log (1 / 2 : ℝ)| = Real.log 2 := by
      rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have l5 : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
    rw [l4, abs_of_nonneg l5]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
  rw [hlR]
  have e : 2 * κ * (Real.log u + Real.log (2 * Real.log u) / 2 + Real.log ρ) - 2 * κ * Real.log u =
      κ * Real.log (2 * Real.log u) + 2 * κ * Real.log ρ := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos (by positivity : (0 : ℝ) < 2 * κ)]
  have := mul_le_mul_of_nonneg_left hlρ (by positivity : (0 : ℝ) ≤ 2 * κ)
  linarith


/-- Backward velocity alignment (`u ≤ 0`, by reflection): the velocity points along `-Y/|Y|`. -/
theorem vel_sub_dir_neg {b : ℝ} {Y Y' : ℝ → ℂ} (h : PairAngle.IsLogPair 1 1 b Y Y') {u : ℝ}
    (hu : u ≤ 0) :
    ‖Y' u + (‖Y' u‖ : ℂ) * (Y u * ((‖Y u‖ : ℂ))⁻¹)‖ ≤ 2 * b / ‖Y u‖ := by
  have h1 := vel_sub_dir_pos h.reflect (u := -u) (by linarith)
  simp only [neg_neg, norm_neg, norm_star] at h1
  have e : Y' u + (‖Y' u‖ : ℂ) * (Y u * ((‖Y u‖ : ℂ))⁻¹) =
      -star (-star (Y' u) - (‖Y' u‖ : ℂ) * (star (Y u) * ((‖Y u‖ : ℂ))⁻¹)) := by
    rw [star_sub, star_neg, star_star, star_mul', star_mul', star_star]
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    ring
  rw [e, norm_neg, norm_star]
  exact h1

end KineticRiesz.Impl.LaneG.I1C2
