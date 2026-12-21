module
public import KineticRiesz.Pro.MainCThreeSum
public import KineticRiesz.Pro.MainCEndpoint

/-! The powers used are exactly the mixed and score powers. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.MainC
open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux KineticRiesz.Exponents
variable {d : ℕ}

variable {N : ℕ} {s e a c₀ c₁ c₂ κ p ξ γ h₀ r : ℝ}

/-- Constants in the mixed inequality with the ordered statistic normalization. -/
def mixConst (D X Y h₀ p : ℝ) :=
  13824 * (max D 0) ^ (1/p) * (|X| * (h₀ ^ (1/(2:ℝ))) * (2*h₀) + |Y| * h₀ ^ (1/p))

theorem mix_windows {U : ℝ} (hU : 1 < U) (hr : 0 < r) (hr1 : r ≤ 1)
    (hh : 0 < h₀) (hrh : r < h₀ * r ^ a)
    (hNr : U ^ (-c₀) ≤ r) (hd : d = 3)
    (hpow : FirstPowers d s e a c₀ c₁ c₂ κ p ξ γ) :
    let h := h₀ * r ^ a
    U ^ (2/p-2) * U ^ (1/(2:ℝ)) *
      (r ^ (((d:ℝ)-1)/2 + 1 - alpha d e) * h ^ (1/(2:ℝ)) * (h/r+1)) ≤
        h₀ ^ (1/(2:ℝ)) * (2*h₀) * U ^ (-γ) ∧
    U ^ (2/p-2) * U ^ (1/p) * (r ^ (((d:ℝ)-1)/p + 1 - alpha d e) * h ^ (1/p) *
        bb d e κ U r ^ (-(max (2 - 5/(2*p)) 0))) ≤ h₀ ^ (1/p) * U ^ (-γ) := by
  obtain ⟨c,hc,rfl⟩ := scale_exponent hU hr hr1 hNr
  have hU0 : 0 < U := by linarith
  have h1 := Real.rpow_le_rpow_of_exponent_le hU.le (hpow.hmixed hd c hc).2
  have h2 := Real.rpow_le_rpow_of_exponent_le hU.le
      (hpow.hbound c ⟨hc.1,hc.2.trans hpow.hc1⟩).1
  intro h
  constructor
  · have hx : 1 ≤ h / U ^ (-c) := (one_le_div hr).mpr hrh.le
    refine le_trans (b := U ^ (2/p-2) * U ^ (1/(2:ℝ)) *
          ((U ^ (-c)) ^ (((d:ℝ)-1)/2 + 1 - alpha d e) * h ^ (1/(2:ℝ)) *
            (h/U ^ (-c) + h/U ^ (-c)))) (by gcongr) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1
      (show 0 ≤ h₀ ^ (1/(2:ℝ)) * (2*h₀) by positivity))
    unfold h
    rw [Real.mul_rpow hh.le (by positivity), div_eq_mul_inv (h₀ * _), ← Real.rpow_neg hU0.le]
    simp only [← Real.rpow_mul hU0.le]
    have he : U ^ mixedPowP e a (1/p) c =
        U ^ (2/p-2) * U ^ (1/(2:ℝ)) * U ^ (-c * (((d:ℝ)-1)/2 + 1 - alpha d e)) *
        U ^ (-c * a * (1/(2:ℝ))) * U ^ (-c*a) * U ^ (- -c) := by
      simp only [← Real.rpow_add hU0]
      congr 1
      unfold mixedPowP xStar alpha
      ring
    rw [he]
    ring
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2
      (show 0 ≤ h₀ ^ (1/p) by positivity))
    unfold h
    rw [bb_eq_rpow hU.le, Real.mul_rpow hh.le (by positivity)]
    simp only [← Real.rpow_mul hU0.le]
    have he : U ^ scorePowP d e a (1/p) κ c =
        U ^ (2/p-2) * U ^ (1/p) * U ^ (-c * (((d:ℝ)-1)/p + 1 - alpha d e)) *
        U ^ (-c * a * (1/p)) * U ^ (-zExpK d e κ c * (-(max (2 - 5 / (2 * p)) 0))) := by
      simp only [← Real.rpow_add hU0]
      congr 1
      unfold scorePowP
      rw [show 5 * (1/p) / 2 = 5 / (2*p) by ring]
      ring
    rw [he]
    ring

#print axioms mix_windows

theorem mixed_power {D X Y : ℝ} (hN : 2 ≤ N) (hr : 0 < r) (hr1 : r ≤ 1)
    (hh : 0 < h₀) (hrh : r < h₀ * r ^ a)
    (hNr : (N:ℝ) ^ (-c₀) ≤ r) (hd : d = 3)
    (hpow : FirstPowers d s e a c₀ c₁ c₂ κ p ξ γ) :
    let h := h₀ * r ^ a
    let b := bb d e κ N r
    ENNReal.ofReal (432 * (N:ℝ) ^ (2/p-2)) *
      (2 * mcost N p (ENNReal.ofReal D ^ (1/p))
        (2 * ENNReal.ofReal (X * r ^ (((d:ℝ)-1)/2 + 1 - alpha d e) * h ^ (1/(2:ℝ)) * (h / r + 1)))
        (2 * ENNReal.ofReal (Y * (r ^ (((d:ℝ)-1)/p + 1 - alpha d e) * h ^ (1/p) *
          b ^ (-(max (2 - 5/(2*p)) 0)))))) ≤ ENNReal.ofReal (mixConst D X Y h₀ p * (N:ℝ)^(-γ)) := by
  intro h b
  have hp : 0 < p := by linarith [hpow.hp.1]
  have hU : (1:ℝ) < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have h0 : 0 < h := by unfold h; positivity
  have hb : 0 < b := by unfold b bb; exact lt_max_of_lt_left (by positivity)
  obtain ⟨h1,h2⟩ := mix_windows hU hr hr1 hh hrh hNr hd hpow
  let X' := r ^ (((d:ℝ)-1)/2 + 1 - alpha d e) * h ^ (1/(2:ℝ)) * (h/r+1)
  let Y' := r ^ (((d:ℝ)-1)/p + 1 - alpha d e) * h ^ (1/p) * b ^ (-(max (2 - 5/(2*p)) 0))
  have hX : 0 ≤ X' := by unfold X'; positivity
  have hY : 0 ≤ Y' := by unfold Y'; positivity
  have hc : ENNReal.ofReal D ^ (1/p) = ENNReal.ofReal ((max D 0) ^ (1/p)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),ENNReal.ofReal_max,
      ENNReal.ofReal_zero,max_eq_left zero_le]
  have hx : X * r ^ (((d:ℝ)-1)/2 + 1 - alpha d e) * h ^ (1/(2:ℝ)) * (h/r+1) ≤ |X| * X' := by
    unfold X'
    simp only [mul_assoc]
    gcongr
    exact le_abs_self _
  have hy : Y * Y' ≤ |Y| * Y' := mul_le_mul_of_nonneg_right (le_abs_self _) hY
  have hd' := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg X))
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg Y)))
      (show 0 ≤ 13824 * (max D 0) ^ (1/p) by positivity)
  rw [hc]
  unfold mcost
  refine le_trans (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right
    (add_le_add (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hx) _) _)
      (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hy) _) _)) _) _) _) ?_
  refine le_trans (le_of_eq ?_) ((ENNReal.ofReal_le_ofReal hd').trans_eq ?_)
  · have h2' : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have h8' : (8:ℝ≥0∞) = ENNReal.ofReal 8 := by norm_num
    rw [h2', h8']
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold X' Y' b h
    ring
  · unfold mixConst
    congr 1
    ring

#print axioms mixed_power
end KineticRiesz.Pro.MainC
