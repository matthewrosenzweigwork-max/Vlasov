module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# lem:pair, row 8: the exponent bookkeeping of eq:Bp (l.1431-1440)

Consumer: the eq:Bp conjunct of `Row8Window` (and the score-only second-range conjunct).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneC.LemPairAux

theorem rpow_monomial {r h b p B E F G : ℝ} (hr : 0 < r) (hh : 0 < h) (hb : 0 < b)
    (hB : 0 ≤ B) :
    (B * r ^ E * h ^ F * b ^ G) ^ (1 / p) =
      B ^ (1 / p) * r ^ (E / p) * h ^ (F / p) * b ^ (G / p) := by
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hB (by positivity), ← Real.rpow_mul hr.le, ← Real.rpow_mul hh.le,
    ← Real.rpow_mul hb.le]
  simp only [div_eq_mul_one_div E p, div_eq_mul_one_div F p, div_eq_mul_one_div G p]

/-- Term 2 of eq:Bp (also the whole second-range score-only bound). -/
theorem bp_real_t2 {d : ℕ} {p r h b s α Cw Q₁ Cm2 A₂ a₂ : ℝ}
    (hp : 1 < p) (hr : 0 < r) (hr1 : r ≤ 1) (hrh : r < h) (hb : 0 < b) (hsα : 1 + s ≤ α)
    (hCw : 0 ≤ Cw) (hQ₁ : 0 ≤ Q₁) (hC2 : 0 ≤ Cm2) (hA₂ : 0 ≤ A₂) (ha₂0 : 0 ≤ a₂)
    (ha₂ : a₂ ≤ A₂ * r ^ (-(1 + s))) :
    ((12 * (3 * r / 2)) ^ (p - 1) * Cw * h * (Q₁ * (3 * r / 2) ^ d) *
        (a₂ ^ p * (Cm2 * b ^ (-(max (2 * p - 5 / 2) 0))))) ^ (1 / p) ≤
      (18 ^ (p - 1) * Cw * Q₁ * (3 / 2) ^ d * Cm2) ^ (1 / p) * A₂ *
        (r ^ (((d : ℝ) - 1) / p + 1 - α) * h ^ (1 / p) * b ^ (-(max (2 - 5 / (2 * p)) 0))) := by
  have hp0 : 0 < p := by linarith
  have hh : 0 < h := hr.trans hrh
  have hip : 0 ≤ 1 / p := by positivity
  set m' := max (2 * p - 5 / 2) 0 with hm'
  set m := max (2 - 5 / (2 * p)) 0 with hm
  have hmm : -m' / p = -m := by
    rw [hm', hm, neg_div, ← max_div_div_right hp0.le]
    congr 2
    · field_simp
    · simp
  have hrd : (3 * r / 2) ^ d = (3 / 2) ^ d * r ^ (d : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]; ring_nf
  have h18 : (12 * (3 * r / 2)) ^ (p - 1) = 18 ^ (p - 1) * r ^ (p - 1) := by
    rw [show 12 * (3 * r / 2) = 18 * r by ring, Real.mul_rpow (by norm_num) hr.le]
  set E := ((d : ℝ) - 1) / p + 1 - α with hE
  have hrE : ∀ {x : ℝ}, E ≤ x → r ^ x ≤ r ^ E := fun hx =>
    Real.rpow_le_rpow_of_exponent_ge hr hr1 hx
  set B := 18 ^ (p - 1) * Cw * Q₁ * (3 / 2) ^ d * Cm2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hmono : (12 * (3 * r / 2)) ^ (p - 1) * Cw * h * (Q₁ * (3 * r / 2) ^ d) *
        (a₂ ^ p * (Cm2 * b ^ (-m'))) ≤
      (B * A₂ ^ p) * r ^ (p - 1 + d + (-(1 + s)) * p) * h ^ (1 : ℝ) * b ^ (-m') := by
    rw [Real.rpow_one, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_mul hr.le, h18, hrd]
    have : a₂ ^ p ≤ (A₂ * r ^ (-(1 + s))) ^ p := Real.rpow_le_rpow ha₂0 ha₂ hp0.le
    rw [Real.mul_rpow hA₂ (by positivity)] at this
    have hbm' : 0 ≤ b ^ (-m') := (Real.rpow_pos_of_pos hb _).le
    have hk : 0 ≤ 18 ^ (p - 1) * r ^ (p - 1) * Cw * h * (Q₁ * ((3 / 2) ^ d * r ^ (d : ℝ))) *
        (Cm2 * b ^ (-m')) := by positivity
    calc 18 ^ (p - 1) * r ^ (p - 1) * Cw * h * (Q₁ * ((3 / 2) ^ d * r ^ (d : ℝ))) *
          (a₂ ^ p * (Cm2 * b ^ (-m')))
        = (18 ^ (p - 1) * r ^ (p - 1) * Cw * h * (Q₁ * ((3 / 2) ^ d * r ^ (d : ℝ))) *
            (Cm2 * b ^ (-m'))) * a₂ ^ p := by ring
      _ ≤ (18 ^ (p - 1) * r ^ (p - 1) * Cw * h * (Q₁ * ((3 / 2) ^ d * r ^ (d : ℝ))) *
            (Cm2 * b ^ (-m'))) * (A₂ ^ p * (r ^ (-(1 + s))) ^ p) :=
          mul_le_mul_of_nonneg_left this hk
      _ = _ := by rw [hB]; ring
  refine (Real.rpow_le_rpow (by positivity) hmono hip).trans (le_of_eq_of_le
    (rpow_monomial hr hh hb (by positivity)) ?_)
  rw [Real.mul_rpow hB0 (by positivity), ← Real.rpow_mul hA₂, mul_one_div_cancel hp0.ne',
    Real.rpow_one, hmm]
  have hx : r ^ ((p - 1 + d + (-(1 + s)) * p) / p) ≤ r ^ E := by
    refine hrE ?_
    rw [hE]
    have : (p - 1 + d + (-(1 + s)) * p) / p = ((d : ℝ) - 1) / p + 1 - (1 + s) := by
      field_simp; ring
    rw [this]; linarith
  calc B ^ (1 / p) * A₂ * r ^ ((p - 1 + d + (-(1 + s)) * p) / p) * h ^ (1 / p) * b ^ (-m)
      ≤ B ^ (1 / p) * A₂ * r ^ E * h ^ (1 / p) * b ^ (-m) := by gcongr
    _ = _ := by ring

/-- The three terms of eq:Bp. Terms 1 and 2: Hölder in time with the occupation time and occint
with `b' = p-1`; term 3: Jensen in time and occint with `b' = p`; then `r < h`. -/
theorem bp_real {d : ℕ} {p r h b s α Cw Q₁ Q₂ Cm1 Cm2 A₁ A₂ A₃ a₁ a₂ a₃ : ℝ}
    (hp : 1 < p) (hr : 0 < r) (hr1 : r ≤ 1) (hrh : r < h) (hb : 0 < b) (hsα : 1 + s ≤ α)
    (hCw : 0 ≤ Cw) (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂) (hC1 : 0 ≤ Cm1) (hC2 : 0 ≤ Cm2)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂) (ha₃0 : 0 ≤ a₃)
    (ha₁ : a₁ ≤ A₁ * r ^ (-(2 + s)) * h) (ha₂ : a₂ ≤ A₂ * r ^ (-(1 + s)))
    (ha₃ : a₃ ≤ A₃ * r ^ (-(1 + s))) :
    ((12 * (3 * r / 2)) ^ (p - 1) * Cw * h * (Q₁ * (3 * r / 2) ^ d) * (a₁ ^ p * Cm1)) ^ (1 / p) +
      ((12 * (3 * r / 2)) ^ (p - 1) * Cw * h * (Q₁ * (3 * r / 2) ^ d) *
        (a₂ ^ p * (Cm2 * b ^ (-(max (2 * p - 5 / 2) 0))))) ^ (1 / p) +
      (h ^ (p - 1) * Cw * h * (Q₂ * (3 * r / 2) ^ d) * (a₃ ^ p * Cm1)) ^ (1 / p) ≤
    ((18 ^ (p - 1) * Cw * Q₁ * (3 / 2) ^ d * Cm1) ^ (1 / p) * A₁ +
      (18 ^ (p - 1) * Cw * Q₁ * (3 / 2) ^ d * Cm2) ^ (1 / p) * A₂ +
      (Cw * Q₂ * (3 / 2) ^ d * Cm1) ^ (1 / p) * A₃) *
      r ^ (((d : ℝ) - 1) / p + 1 - α) * h ^ (1 / p) *
      (h / r + b ^ (-(max (2 - 5 / (2 * p)) 0))) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hh : 0 < h := hr.trans hrh
  have hip : 0 ≤ 1 / p := by positivity
  set m' := max (2 * p - 5 / 2) 0 with hm'
  set m := max (2 - 5 / (2 * p)) 0 with hm
  have hmm : -m' / p = -m := by
    rw [hm', hm, neg_div, ← max_div_div_right hp0.le]
    congr 2
    · field_simp
    · simp
  have hrd : (3 * r / 2) ^ d = (3 / 2) ^ d * r ^ (d : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]; ring_nf
  have h18 : (12 * (3 * r / 2)) ^ (p - 1) = 18 ^ (p - 1) * r ^ (p - 1) := by
    rw [show 12 * (3 * r / 2) = 18 * r by ring, Real.mul_rpow (by norm_num) hr.le]
  set E := ((d : ℝ) - 1) / p + 1 - α with hE
  have hrE : ∀ {x : ℝ}, E ≤ x → r ^ x ≤ r ^ E := fun hx =>
    Real.rpow_le_rpow_of_exponent_ge hr hr1 hx
  have hbm : 0 < b ^ (-m) := Real.rpow_pos_of_pos hb _
  have hbm0 : 0 ≤ b ^ (-m) := hbm.le
  -- term 1
  have t1 : ((12 * (3 * r / 2)) ^ (p - 1) * Cw * h * (Q₁ * (3 * r / 2) ^ d) * (a₁ ^ p * Cm1)) ^
      (1 / p) ≤ (18 ^ (p - 1) * Cw * Q₁ * (3 / 2) ^ d * Cm1) ^ (1 / p) * A₁ *
        (r ^ E * h ^ (1 / p) * (h / r)) := by
    set B := 18 ^ (p - 1) * Cw * Q₁ * (3 / 2) ^ d * Cm1 with hB
    have hB0 : 0 ≤ B := by positivity
    have hmono : (12 * (3 * r / 2)) ^ (p - 1) * Cw * h * (Q₁ * (3 * r / 2) ^ d) * (a₁ ^ p * Cm1) ≤
        (B * A₁ ^ p) * r ^ (p - 1 + d + (-(2 + s)) * p) * h ^ (1 + p) * b ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_mul hr.le,
        Real.rpow_add hh, Real.rpow_one, h18, hrd]
      have : a₁ ^ p ≤ (A₁ * r ^ (-(2 + s)) * h) ^ p := Real.rpow_le_rpow ha₁0 ha₁ hp0.le
      rw [Real.mul_rpow (by positivity) hh.le, Real.mul_rpow hA₁ (by positivity)] at this
      have hk : 0 ≤ 18 ^ (p - 1) * r ^ (p - 1) * Cw * h * (Q₁ * ((3 / 2) ^ d * r ^ (d : ℝ))) *
          Cm1 := by positivity
      calc 18 ^ (p - 1) * r ^ (p - 1) * Cw * h * (Q₁ * ((3 / 2) ^ d * r ^ (d : ℝ))) * (a₁ ^ p * Cm1)
          = (18 ^ (p - 1) * r ^ (p - 1) * Cw * h * (Q₁ * ((3 / 2) ^ d * r ^ (d : ℝ))) * Cm1) *
              a₁ ^ p := by ring
        _ ≤ (18 ^ (p - 1) * r ^ (p - 1) * Cw * h * (Q₁ * ((3 / 2) ^ d * r ^ (d : ℝ))) * Cm1) *
              (A₁ ^ p * (r ^ (-(2 + s))) ^ p * h ^ p) := mul_le_mul_of_nonneg_left this hk
        _ = _ := by rw [hB]; ring
    refine (Real.rpow_le_rpow (by positivity) hmono hip).trans (le_of_eq_of_le
      (rpow_monomial hr hh hb (by positivity)) ?_)
    rw [Real.mul_rpow hB0 (by positivity), ← Real.rpow_mul hA₁, mul_one_div_cancel hp0.ne',
      Real.rpow_one, zero_div, Real.rpow_zero, mul_one]
    have hx : r ^ ((p - 1 + d + (-(2 + s)) * p) / p) ≤ r ^ E * r⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
      refine Real.rpow_le_rpow_of_exponent_ge hr hr1 ?_
      rw [hE]
      have : (p - 1 + d + (-(2 + s)) * p) / p = ((d : ℝ) - 1) / p - 1 - s := by
        field_simp; ring
      rw [this]; linarith
    have hy : h ^ ((1 + p) / p) = h ^ (1 / p) * h := by
      rw [show (1 + p) / p = 1 / p + 1 by field_simp, Real.rpow_add hh, Real.rpow_one]
    rw [hy]
    calc B ^ (1 / p) * A₁ * r ^ ((p - 1 + d + (-(2 + s)) * p) / p) * (h ^ (1 / p) * h)
        ≤ B ^ (1 / p) * A₁ * (r ^ E * r⁻¹) * (h ^ (1 / p) * h) := by gcongr
      _ = _ := by rw [div_eq_mul_inv]; ring
  have t2 := bp_real_t2 (d := d) (α := α) hp hr hr1 hrh hb hsα hCw hQ₁ hC2 hA₂ ha₂0 ha₂
  -- term 3
  have t3 : (h ^ (p - 1) * Cw * h * (Q₂ * (3 * r / 2) ^ d) * (a₃ ^ p * Cm1)) ^ (1 / p) ≤
      (Cw * Q₂ * (3 / 2) ^ d * Cm1) ^ (1 / p) * A₃ * (r ^ E * h ^ (1 / p) * (h / r)) := by
    set B := Cw * Q₂ * (3 / 2) ^ d * Cm1 with hB
    have hB0 : 0 ≤ B := by positivity
    have hmono : h ^ (p - 1) * Cw * h * (Q₂ * (3 * r / 2) ^ d) * (a₃ ^ p * Cm1) ≤
        (B * A₃ ^ p) * r ^ ((d : ℝ) + (-(1 + s)) * p) * h ^ p * b ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one, Real.rpow_add hr, Real.rpow_mul hr.le, hrd]
      have : a₃ ^ p ≤ (A₃ * r ^ (-(1 + s))) ^ p := Real.rpow_le_rpow ha₃0 ha₃ hp0.le
      rw [Real.mul_rpow hA₃ (by positivity)] at this
      have hk : 0 ≤ h ^ (p - 1) * Cw * h * (Q₂ * ((3 / 2) ^ d * r ^ (d : ℝ))) * Cm1 := by
        positivity
      have hhp : h ^ (p - 1) * h = h ^ p := by
        rw [← Real.rpow_add_one hh.ne']; ring_nf
      calc h ^ (p - 1) * Cw * h * (Q₂ * ((3 / 2) ^ d * r ^ (d : ℝ))) * (a₃ ^ p * Cm1)
          = (h ^ (p - 1) * Cw * h * (Q₂ * ((3 / 2) ^ d * r ^ (d : ℝ))) * Cm1) * a₃ ^ p := by ring
        _ ≤ (h ^ (p - 1) * Cw * h * (Q₂ * ((3 / 2) ^ d * r ^ (d : ℝ))) * Cm1) *
              (A₃ ^ p * (r ^ (-(1 + s))) ^ p) := mul_le_mul_of_nonneg_left this hk
        _ = B * A₃ ^ p * (r ^ (d : ℝ) * (r ^ (-(1 + s))) ^ p) * (h ^ (p - 1) * h) := by
            rw [hB]; ring
        _ = _ := by rw [hhp]
    refine (Real.rpow_le_rpow (by positivity) hmono hip).trans (le_of_eq_of_le
      (rpow_monomial hr hh hb (by positivity)) ?_)
    rw [Real.mul_rpow hB0 (by positivity), ← Real.rpow_mul hA₃, mul_one_div_cancel hp0.ne',
      Real.rpow_one, zero_div, Real.rpow_zero, mul_one, div_self hp0.ne', Real.rpow_one]
    have hsplit : r ^ (((d : ℝ) + (-(1 + s)) * p) / p) =
        r ^ E * r⁻¹ * r ^ (1 / p) * r ^ (α - (1 + s)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr, hE]
      congr 1
      field_simp; ring
    have hx1 : r ^ (α - (1 + s)) ≤ 1 := Real.rpow_le_one hr.le hr1 (by linarith)
    have hx2 : r ^ (1 / p) ≤ h ^ (1 / p) := Real.rpow_le_rpow hr.le hrh.le hip
    rw [hsplit]
    have hq : 0 ≤ r ^ E * r⁻¹ := by positivity
    calc B ^ (1 / p) * A₃ * (r ^ E * r⁻¹ * r ^ (1 / p) * r ^ (α - (1 + s))) * h
        ≤ B ^ (1 / p) * A₃ * (r ^ E * r⁻¹ * h ^ (1 / p) * 1) * h := by
          gcongr
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hK1 : 0 ≤ (18 ^ (p - 1) * Cw * Q₁ * (3 / 2) ^ d * Cm1) ^ (1 / p) * A₁ := by positivity
  have hK2 : 0 ≤ (18 ^ (p - 1) * Cw * Q₁ * (3 / 2) ^ d * Cm2) ^ (1 / p) * A₂ := by positivity
  have hK3 : 0 ≤ (Cw * Q₂ * (3 / 2) ^ d * Cm1) ^ (1 / p) * A₃ := by positivity
  have hX0 : 0 ≤ r ^ E * h ^ (1 / p) := by positivity
  have hhr : 0 ≤ h / r := by positivity
  calc _ ≤ (18 ^ (p - 1) * Cw * Q₁ * (3 / 2) ^ d * Cm1) ^ (1 / p) * A₁ *
          (r ^ E * h ^ (1 / p) * (h / r)) +
        (18 ^ (p - 1) * Cw * Q₁ * (3 / 2) ^ d * Cm2) ^ (1 / p) * A₂ *
          (r ^ E * h ^ (1 / p) * b ^ (-m)) +
        (Cw * Q₂ * (3 / 2) ^ d * Cm1) ^ (1 / p) * A₃ * (r ^ E * h ^ (1 / p) * (h / r)) :=
        add_le_add (add_le_add t1 t2) t3
    _ ≤ _ := by
      have e1 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hbm0 : h / r ≤ h / r + b ^ (-m))
        (mul_nonneg hK1 hX0)
      have e2 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hhr : b ^ (-m) ≤ h / r + b ^ (-m))
        (mul_nonneg hK2 hX0)
      have e3 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hbm0 : h / r ≤ h / r + b ^ (-m))
        (mul_nonneg hK3 hX0)
      nlinarith [e1, e2, e3]

end KineticRiesz.Impl.LaneC.LemPairAux
