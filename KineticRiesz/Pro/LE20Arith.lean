module

public import KineticRiesz.Pro.LE20Tonelli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

/-- The `I_u`-term of the final `u`-integrand is at most `C b^{p-2a}`. -/
theorem term_one_arith {b u a p R0 Cg Vol C14 A θ : ℝ}
    (hb : 0 < b) (hρ : 2 * b + 4 * R0 * u ≤ 1) (hu : 0 < u) (hR0 : 0 ≤ R0) (ha1 : 1 ≤ a) (hap : a ≤ p)
    (hCg : 0 ≤ Cg) (hVol : 0 ≤ Vol) (hC14 : 0 ≤ C14) (hA : 0 ≤ A) (hθ : 0 ≤ θ) :
    Cg * b ^ (-a) * (1 + u / b) *
      (Vol * (C14 * kerMin p (u / b)) * (A * (2 * b + 4 * R0 * u) ^ p + A * θ * (2 * b + 4 * R0 * u) ^ (p - a))) ≤
    (Cg * (Vol * C14 * (A * (1 + θ)) * (2 + 4 * R0) ^ (p - a) * 2 ^ (1 + p - a))) * b ^ (p - 2 * a) := by
  set t : ℝ := u / b with ht
  have ht0 : 0 ≤ t := div_nonneg hu.le hb.le
  have hut : u = t * b := by rw [ht]; field_simp
  set ρ : ℝ := 2 * b + 4 * R0 * u with hρdef
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have hpa : 0 ≤ p - a := by linarith
  have hk0 : 0 ≤ kerMin p t := kerMin_nonneg p t
  have e1 : ρ ^ p ≤ ρ ^ (p - a) := Real.rpow_le_rpow_of_exponent_ge hρpos hρ (by linarith)
  have e2 : ρ ≤ (2 + 4 * R0) * ((1 + t) * b) := by
    rw [hρdef, hut]; nlinarith [mul_nonneg hR0 ht0, hb.le, mul_nonneg (mul_nonneg hR0 ht0) hb.le, mul_nonneg hR0 hb.le]
  have e3 : ρ ^ (p - a) ≤ (2 + 4 * R0) ^ (p - a) * ((1 + t) * b) ^ (p - a) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow hρpos.le e2 hpa
  have e4 := u_arith hb ht0 ha1 hap
  have e5 : A * ρ ^ p + A * θ * ρ ^ (p - a) ≤ A * (1 + θ) * ((2 + 4 * R0) ^ (p - a) * ((1 + t) * b) ^ (p - a)) := by
    have hA' : 0 ≤ A * θ := mul_nonneg hA hθ
    calc A * ρ ^ p + A * θ * ρ ^ (p - a) ≤ A * ρ ^ (p - a) + A * θ * ρ ^ (p - a) :=
          add_le_add_left (mul_le_mul_of_nonneg_left e1 hA) _
      _ = A * (1 + θ) * ρ ^ (p - a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e3 (by positivity)
  have hbexp : b ^ (-a) * b ^ (p - a) = b ^ (p - 2 * a) := by
    rw [← Real.rpow_add hb]; congr 1; ring
  have h2b : 0 ≤ (2 + 4 * R0) ^ (p - a) := Real.rpow_nonneg (by positivity) _
  calc Cg * b ^ (-a) * (1 + u / b) *
        (Vol * (C14 * kerMin p (u / b)) * (A * ρ ^ p + A * θ * ρ ^ (p - a)))
      ≤ Cg * b ^ (-a) * (1 + t) *
        (Vol * (C14 * kerMin p t) * (A * (1 + θ) * ((2 + 4 * R0) ^ (p - a) * ((1 + t) * b) ^ (p - a)))) := by
        rw [← ht]
        gcongr
    _ = (Cg * (Vol * C14 * (A * (1 + θ)) * (2 + 4 * R0) ^ (p - a))) * b ^ (-a) *
        ((1 + t) * kerMin p t * ((1 + t) * b) ^ (p - a)) := by ring
    _ ≤ (Cg * (Vol * C14 * (A * (1 + θ)) * (2 + 4 * R0) ^ (p - a))) * b ^ (-a) *
        (2 ^ (1 + p - a) * b ^ (p - a)) := by
        gcongr
    _ = (Cg * (Vol * C14 * (A * (1 + θ)) * (2 + 4 * R0) ^ (p - a) * 2 ^ (1 + p - a))) * b ^ (p - 2 * a) := by
        rw [← hbexp]; ring

/-- The `b^p`-term of the final `u`-integrand is at most `2 C b^{p-2a}`. -/
theorem term_two_arith {b u a p Cg Q0 : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hu : 0 < u) (huL : u ≤ Real.sqrt b)
    (ha1 : 1 ≤ a) (hCg : 0 ≤ Cg) (hQ0 : 0 ≤ Q0) :
    Cg * b ^ (-a) * (1 + u / b) * (b ^ p * Q0) ≤ (Cg * (2 * Q0)) * b ^ (p - 2 * a) := by
  have hsq : Real.sqrt b ≤ 1 := by rw [Real.sqrt_le_one]; exact hb1
  have hbu : (1 + u / b) * b ≤ 2 := by
    have : (1 + u / b) * b = b + u := by field_simp
    rw [this]; linarith
  have hb3 : b ^ (-a) * b ^ p = b * b ^ (p - a - 1) := by
    rw [← Real.rpow_add hb]
    have : -a + p = 1 + (p - a - 1) := by ring
    rw [this, Real.rpow_add hb, Real.rpow_one]
  have hb4 : b ^ (p - a - 1) ≤ b ^ (p - 2 * a) := Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)
  have hb5 : 0 ≤ b ^ (p - a - 1) := Real.rpow_nonneg hb.le _
  calc Cg * b ^ (-a) * (1 + u / b) * (b ^ p * Q0)
      = (Cg * Q0) * ((1 + u / b) * (b ^ (-a) * b ^ p)) := by ring
    _ = (Cg * Q0) * (((1 + u / b) * b) * b ^ (p - a - 1)) := by rw [hb3]; ring
    _ ≤ (Cg * Q0) * (2 * b ^ (p - a - 1)) := by gcongr
    _ ≤ (Cg * Q0) * (2 * b ^ (p - 2 * a)) := by gcongr
    _ = (Cg * (2 * Q0)) * b ^ (p - 2 * a) := by ring

end KineticRiesz.Impl.LaneP.LemEst
