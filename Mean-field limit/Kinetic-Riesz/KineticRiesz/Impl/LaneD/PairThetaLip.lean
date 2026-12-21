module

public import KineticRiesz.Impl.LaneD.PairThetaRange

/-!
# th:failure (i), I1-pos step L4 (Fi2), flow-free part: `thetaPos` is Lipschitz on `[a,b] ⊂ (0,1)`

Author: worker-D. Reviewer: worker-B. Plan: Workers/D/I1POS_PLAN.txt (L4); route PRD-55, binding
note N5 (direct difference estimate of the integrand, dominated by `C (1 - u²)^{-1/2} |η - η'|`;
no differentiation under the integral).

Source: eq:angle (l.5858-5860), `θ = ∫₀¹ ((1 - η u^s)/(1 - η) - u²)^{-1/2} du`.

Consumer: the Lipschitz left inverse of the central-phase map (L4, `η ↦ θ ↦ n±`).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.PairThetaLip

open MeasureTheory Set Filter Topology intervalIntegral KineticRiesz.LaneG
open KineticRiesz.Impl.LaneD.PairThetaRange

theorem inv_sqrt_sub_le {X Y m q D : ℝ} (hq : 0 < q) (hm : 0 < m) (hX : q ≤ X) (hY : q ≤ Y)
    (hXm : m ≤ X) (hD : |X - Y| ≤ D) :
    |1 / √X - 1 / √Y| ≤ D / (m * √q) := by
  have hX0 : 0 < X := hq.trans_le hX
  have hY0 : 0 < Y := hq.trans_le hY
  have sX := Real.sqrt_pos.2 hX0
  have sY := Real.sqrt_pos.2 hY0
  have sq := Real.sqrt_pos.2 hq
  have hXX : √X * √X = X := Real.mul_self_sqrt hX0.le
  have hYY : √Y * √Y = Y := Real.mul_self_sqrt hY0.le
  have hsq : √q ≤ √Y := Real.sqrt_le_sqrt hY
  have hden : 0 < √X * √Y * (√X + √Y) := mul_pos (mul_pos sX sY) (add_pos sX sY)
  have key : 1 / √X - 1 / √Y = (Y - X) / (√X * √Y * (√X + √Y)) := by
    rw [eq_div_iff hden.ne']
    have e1 : (1 / √X - 1 / √Y) * (√X * √Y * (√X + √Y)) = (√Y - √X) * (√X + √Y) := by
      field_simp
    rw [e1]
    linear_combination hYY - hXX
  have hlow : m * √q ≤ √X * √Y * (√X + √Y) := by
    have h1 : m * √q ≤ X * √Y := mul_le_mul hXm hsq sq.le hX0.le
    have h2 : X * √Y = √X * √X * √Y := by rw [hXX]
    nlinarith [mul_pos (mul_pos sX sY) sY]
  rw [key, abs_div, abs_of_pos hden, abs_sub_comm]
  exact div_le_div₀ ((abs_nonneg _).trans hD) hD (mul_pos hm sq) hlow

theorem ratio_sub_le {a b η η' : ℝ} (hb : b < 1) (hη : η ∈ Icc a b) (hη' : η' ∈ Icc a b) :
    |η / (1 - η) - η' / (1 - η')| ≤ |η - η'| / (1 - b) ^ 2 := by
  have h1 : 0 < 1 - η := by linarith [hη.2]
  have h2 : 0 < 1 - η' := by linarith [hη'.2]
  have hb0 : 0 < 1 - b := by linarith
  have e : η / (1 - η) - η' / (1 - η') = (η - η') / ((1 - η) * (1 - η')) := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (mul_pos h1 h2)]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hb0 2) ?_
  rw [sq]
  exact mul_le_mul (by linarith [hη.2]) (by linarith [hη'.2]) hb0.le h1.le

/-- `η / (1 - η) ≥ η` for `η ∈ [0,1)`. -/
theorem le_ratio {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) : η ≤ η / (1 - η) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- N5: the integrand difference is dominated by `C (1 - u²)^{-1/2} |η - η'|`. -/
theorem thetaPos_integrand_sub_le {s a b η η' u : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : b < 1)
    (hη : η ∈ Icc a b) (hη' : η' ∈ Icc a b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖((1 - η * u ^ s) / (1 - η) - u ^ 2) ^ (-(1 / 2 : ℝ)) -
        ((1 - η' * u ^ s) / (1 - η') - u ^ 2) ^ (-(1 / 2 : ℝ))‖ ≤
      |η - η'| / (a * (1 - b) ^ 2) * (1 - u ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hηI : η ∈ Ico (0 : ℝ) 1 := ⟨ha.le.trans hη.1, hη.2.trans_lt hb⟩
  have hη'I : η' ∈ Ico (0 : ℝ) 1 := ⟨ha.le.trans hη'.1, hη'.2.trans_lt hb⟩
  have hq := one_sub_sq_pos hu
  have hus : u ^ s < 1 := Real.rpow_lt_one hu.1.le hu.2 hs
  have hw : 0 < 1 - u ^ s := by linarith
  have hb0 : 0 < 1 - b := by linarith
  set X := (1 - η * u ^ s) / (1 - η) - u ^ 2 with hXdef
  set Y := (1 - η' * u ^ s) / (1 - η') - u ^ 2 with hYdef
  have hXe : X = (1 - u ^ 2) + η / (1 - η) * (1 - u ^ s) := basePos_eq hηI.2.ne
  have hYe : Y = (1 - u ^ 2) + η' / (1 - η') * (1 - u ^ s) := basePos_eq hη'I.2.ne
  have hX : 1 - u ^ 2 ≤ X := basePos_ge hs hηI hu
  have hY : 1 - u ^ 2 ≤ Y := basePos_ge hs hη'I hu
  have hr : a ≤ η / (1 - η) := hη.1.trans (le_ratio hηI.1 hηI.2)
  have hXm : a * (1 - u ^ s) ≤ X := by rw [hXe]; nlinarith
  have hD : |X - Y| ≤ |η - η'| / (1 - b) ^ 2 * (1 - u ^ s) := by
    rw [hXe, hYe, show 1 - u ^ 2 + η / (1 - η) * (1 - u ^ s) - (1 - u ^ 2 + η' / (1 - η') *
      (1 - u ^ s)) = (η / (1 - η) - η' / (1 - η')) * (1 - u ^ s) by ring, abs_mul,
      abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right (ratio_sub_le hb hη hη') hw.le
  rw [Real.norm_eq_abs, rpow_neg_half_eq (hq.le.trans hX), rpow_neg_half_eq (hq.le.trans hY),
    rpow_neg_half_eq hq.le]
  refine (inv_sqrt_sub_le hq (mul_pos ha hw) hX hY hXm hD).trans (le_of_eq ?_)
  have hsq := Real.sqrt_pos.2 hq
  field_simp

/-- `|θ(η) - θ(η')| ≤ (π/2) / (a (1-b)²) · |η - η'|` on `[a,b] ⊂ (0,1)`. -/
theorem thetaPos_sub_le {s a b η η' : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : b < 1)
    (hη : η ∈ Icc a b) (hη' : η' ∈ Icc a b) :
    |PairAngle.thetaPos s η - PairAngle.thetaPos s η'| ≤
      Real.pi / 2 / (a * (1 - b) ^ 2) * |η - η'| := by
  have hηI : η ∈ Ico (0 : ℝ) 1 := ⟨ha.le.trans hη.1, hη.2.trans_lt hb⟩
  have hη'I : η' ∈ Ico (0 : ℝ) 1 := ⟨ha.le.trans hη'.1, hη'.2.trans_lt hb⟩
  unfold PairAngle.thetaPos
  rw [← intervalIntegral.integral_sub (intervalIntegrable_thetaPos hs hηI)
    (intervalIntegrable_thetaPos hs hη'I), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    (domInt.const_mul (|η - η'| / (a * (1 - b) ^ 2)))).trans (le_of_eq ?_)
  · filter_upwards [ae_Ioo fun u hu => thetaPos_integrand_sub_le hs ha hb hη hη' hu] with u hu hmem
    exact hu (by rwa [uIoc_of_le zero_le_one])
  · rw [intervalIntegral.integral_const_mul, integral_dom]
    ring

theorem lipschitzOnWith_thetaPos {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : b < 1) :
    LipschitzOnWith (Real.toNNReal (Real.pi / 2 / (a * (1 - b) ^ 2))) (PairAngle.thetaPos s)
      (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun η hη η' hη' => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (div_nonneg Real.pi_div_two_pos.le (mul_nonneg ha.le (sq_nonneg _)))]
  exact thetaPos_sub_le hs ha hb hη hη'

end KineticRiesz.Impl.LaneD.PairThetaLip
