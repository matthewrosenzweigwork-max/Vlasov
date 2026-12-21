module
public import KineticRiesz.Impl.LaneD.PairForward
public import KineticRiesz.Impl.LaneD.PairInverse
public import KineticRiesz.Impl.LaneD.PairScale

/-! Quantitative inverse estimate for the angle integral in lines 5858–5860.
The square-root denominator is bounded above on every closed shape interval
contained in (0,1). This gives a positive lower bound on the angular change
per unit change of shape by integration against 1 - u ^ s. -/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory Set Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneD KineticRiesz.Impl.LaneD.PairThetaRange
  KineticRiesz.Impl.LaneD.PairInverse intervalIntegral

variable {d : ℕ}

theorem reciprocal_sqrt_gap {x y D : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hD : √y ≤ D) :
    y-x ≤ D * D * (D+D) * (1 / √x - 1 / √y) := by
  have hy := hx.trans_le hxy
  have hp := Real.sqrt_pos.mpr hx
  have hp' := Real.sqrt_pos.mpr hy
  have h₁ := Real.sqrt_le_sqrt hxy
  have hd : 0 < D := hp'.trans_le hD
  have h₂ := h₁.trans hD
  have h₃ := sub_nonneg.mpr (one_div_le_one_div_of_le hp h₁)
  calc
    _ = √x * √y * (√x + √y) * (1 / √x - 1 / √y) := by
      have hq : √x * √y * (1 / √x - 1 / √y) = √y - √x := by field_simp
      rw [mul_right_comm, hq, add_comm (√x), mul_comm, ← sq_sub_sq,
          Real.sq_sqrt hy.le, Real.sq_sqrt hx.le]
    _ ≤ _ := by gcongr

theorem theta_gap_pt {s b η η' u : ℝ} (hs : 0 < s) (hb : b < 1)
    (he : 0 ≤ η) (hee : η ≤ η') (he' : η' ≤ b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    let D := √(1/(1-b))
    (η'-η) * (1-u^s) ≤ D * D * (D+D) *
      (((1 - η * u ^ s) / (1 - η) - u ^ 2) ^ (-(1 / 2 : ℝ)) -
        ((1 - η' * u ^ s) / (1 - η') - u ^ 2) ^ (-(1 / 2 : ℝ))) := by
  have hη : η ∈ Ico (0:ℝ) 1 := ⟨he,(hee.trans he').trans_lt hb⟩
  have hη' : η' ∈ Ico (0:ℝ) 1 := ⟨he.trans hee,he'.trans_lt hb⟩
  let X := (1 - η * u ^ s) / (1 - η) - u ^ 2
  let Y := (1 - η' * u ^ s) / (1 - η') - u ^ 2
  have hpos : 0 < X := (one_sub_sq_pos hu).trans_le (basePos_ge hs hη hu)
  have hv : 0 ≤ 1-u^s := sub_nonneg.mpr (Real.rpow_le_one hu.1.le hu.2.le hs.le)
  have hd : 0 < 1 - η := sub_pos.mpr hη.2
  have hd' : 0 < 1 - η' := sub_pos.mpr hη'.2
  have hdiff : (η'-η)*(1-u^s) ≤ Y-X := by
    unfold X Y
    rw [basePos_eq hη.2.ne, basePos_eq hη'.2.ne, add_sub_add_left_eq_sub, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hv
    rw [show η'/(1-η')-η/(1-η) = (η'-η)/((1-η')*(1-η)) by field_simp; ring]
    rw [le_div_iff₀ (mul_pos hd' hd)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hee)
      (mul_le_one₀ (by linarith [hη'.1]) hd.le (by linarith))
  have hxy := sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hee) hv).trans hdiff)
  have hmax : Y ≤ 1/(1-b) := by
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    exact div_le_div₀ (by norm_num)
      (sub_le_self _ (mul_nonneg hη'.1 (Real.rpow_nonneg hu.1.le _))) (by linarith) (by linarith)
  dsimp only
  rw [rpow_neg_half_eq hpos.le, rpow_neg_half_eq (hpos.le.trans hxy)]
  exact hdiff.trans (reciprocal_sqrt_gap hpos hxy (Real.sqrt_le_sqrt hmax))



theorem theta_gap {s b : ℝ} (hs : 0 < s) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ η ∈ Icc 0 b, ∀ η' ∈ Icc 0 b,
      |η - η'| ≤ C * |pairTheta s η - pairTheta s η'| := by
  let D := √(1/(1-b))
  let A := D*D*(D+D)
  let I := ∫ u in (0:ℝ)..1, 1-u^s
  have hI : IntervalIntegrable (fun u => 1-u^s) volume (0:ℝ) 1 :=
    (show Continuous (fun u : ℝ => 1-u^s) by fun_prop).intervalIntegrable _ _
  have hi : 0 < I := by
    have hi' := integral_lt_of_lt (f := fun _ => (0:ℝ)) intervalIntegrable_const hI
      (fun _ hu => sub_pos.mpr (Real.rpow_lt_one hu.1.le hu.2 hs))
    simpa [I] using hi'
  have hD : 0 < D := Real.sqrt_pos.mpr (one_div_pos.mpr (sub_pos.mpr hb))
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A/I,by positivity,?_⟩
  have hmain : ∀ η ∈ Icc 0 b, ∀ η' ∈ Icc 0 b, η ≤ η' →
      |η - η'| ≤ A/I * |pairTheta s η - pairTheta s η'| := by
    intro η hη η' hη' he
    have i := intervalIntegrable_thetaPos hs ⟨hη.1,hη.2.trans_lt hb⟩
    have i' := intervalIntegrable_thetaPos hs ⟨hη'.1,hη'.2.trans_lt hb⟩
    have hin : (η'-η)*I ≤ A*(PairAngle.thetaPos s η-PairAngle.thetaPos s η') := by
      unfold I PairAngle.thetaPos
      rw [← integral_sub i i', ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.integral_mono_ae (hI.const_mul _).1 ((i.sub i').const_mul _).1 ?_
      apply (ae_restrict_iff' measurableSet_Ioc).2
      filter_upwards [ae_Ioo fun _ hu => theta_gap_pt hs hb hη.1 he hη'.2 hu] with u hu hx
      exact hu (by rwa [uIoc_of_le zero_le_one])
    simp only [pairTheta,ite_eq_right hs.ne',abs_sub_comm η η',abs_of_nonneg (sub_nonneg.mpr he)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hi]
    exact hin.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA.le)
  intro η hη η' hη'
  rcases le_total η η' with h|h
  · exact hmain η hη η' hη' h
  · rw [abs_sub_comm, abs_sub_comm (pairTheta s η)]
    exact hmain η' hη' η hη h

end KineticRiesz.Pro.Round

