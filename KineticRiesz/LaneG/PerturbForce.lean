module

public import KineticRiesz.Frozen.Shared.rieszForce
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! lem:perturb provider, piece P1: the force difference bound (l.6299-6302). -/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

open Set

/-- `b^{-p} - a^{-p} ≤ p (a - b) b^{-p-1}` for `0 < b ≤ a`, `0 ≤ p`. -/
theorem rpow_neg_sub_le {p a b : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (hba : b ≤ a) :
    b ^ (-p) - a ^ (-p) ≤ p * (a - b) * b ^ (-p - 1) := by
  have hderiv : ∀ x ∈ Icc b a, HasDerivWithinAt (fun r : ℝ => r ^ (-p)) (-p * x ^ (-p - 1)) (Icc b a) x :=
    fun x hx => (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1] : x ≠ 0))).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico b a, ‖-p * x ^ (-p - 1)‖ ≤ p * b ^ (-p - 1) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [norm_mul, norm_neg, Real.norm_of_nonneg hp, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb hx.1 (by linarith)) hp
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound a ⟨hba, le_rfl⟩
  rw [Real.norm_eq_abs] at h
  have := neg_abs_le (a ^ (-p) - b ^ (-p))
  nlinarith

/-- Ordered half of the difference bound: `‖K(x) - K(y)‖ ≤ (s+3) |x-y| |y|^{-s-2}` if `0 < |y| ≤ |x|`. -/
theorem rieszForce_sub_le_of_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {x y : Pos d} (hy : y ≠ 0)
    (hyx : ‖y‖ ≤ ‖x‖) :
    ‖rieszForce s x - rieszForce s y‖ ≤ (s + 3) * ‖x - y‖ * ‖y‖ ^ (-(s + 2)) := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hy0 hyx
  unfold rieszForce
  have hdec : (‖x‖ ^ (s + 2))⁻¹ • x - (‖y‖ ^ (s + 2))⁻¹ • y =
      (‖x‖ ^ (s + 2))⁻¹ • (x - y) + ((‖x‖ ^ (s + 2))⁻¹ - (‖y‖ ^ (s + 2))⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [hdec, ← Real.rpow_neg hx0.le, ← Real.rpow_neg hy0.le]
  have hxy : ‖x‖ ^ (-(s + 2)) ≤ ‖y‖ ^ (-(s + 2)) :=
    Real.rpow_le_rpow_of_nonpos hy0 hyx (by linarith)
  have hmvt := rpow_neg_sub_le (p := s + 2) (by linarith) hy0 hyx
  have hnn : 0 ≤ ‖y‖ ^ (-(s + 2)) - ‖x‖ ^ (-(s + 2)) := by linarith
  have hdiff : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  have hpow : ‖y‖ ^ (-(s + 2) - 1) * ‖y‖ = ‖y‖ ^ (-(s + 2)) := by
    rw [← Real.rpow_add_one hy0.ne']; ring_nf
  calc ‖‖x‖ ^ (-(s + 2)) • (x - y) + (‖x‖ ^ (-(s + 2)) - ‖y‖ ^ (-(s + 2))) • y‖
      ≤ ‖x‖ ^ (-(s + 2)) * ‖x - y‖ + (‖y‖ ^ (-(s + 2)) - ‖x‖ ^ (-(s + 2))) * ‖y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.norm_eq_abs,
          abs_sub_comm, abs_of_nonneg hnn]
    _ ≤ ‖y‖ ^ (-(s + 2)) * ‖x - y‖ + (s + 2) * ‖x - y‖ * ‖y‖ ^ (-(s + 2)) := by
        have h1 : (‖y‖ ^ (-(s + 2)) - ‖x‖ ^ (-(s + 2))) * ‖y‖ ≤
            (s + 2) * (‖x‖ - ‖y‖) * ‖y‖ ^ (-(s + 2) - 1) * ‖y‖ := by
          have := mul_le_mul_of_nonneg_right hmvt hy0.le
          simpa [neg_add] using this
        have h2 : (s + 2) * (‖x‖ - ‖y‖) * ‖y‖ ^ (-(s + 2) - 1) * ‖y‖ ≤
            (s + 2) * ‖x - y‖ * ‖y‖ ^ (-(s + 2)) := by
          rw [mul_assoc _ (‖y‖ ^ _), hpow]
          gcongr
        nlinarith [norm_nonneg (x - y), Real.rpow_nonneg hy0.le (-(s + 2))]
    _ = (s + 3) * ‖x - y‖ * ‖y‖ ^ (-(s + 2)) := by ring

/-- l.6299-6302: `|K_s(x) - K_s(y)| ≤ C |x-y| (|x|^{-s-2} + |y|^{-s-2})`, `C = s + 3`, for `x, y ≠ 0`. -/
theorem rieszForce_sub_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {x y : Pos d} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖rieszForce s x - rieszForce s y‖ ≤
      (s + 3) * ‖x - y‖ * (‖x‖ ^ (-(s + 2)) + ‖y‖ ^ (-(s + 2))) := by
  have hx0 := Real.rpow_nonneg (norm_nonneg x) (-(s + 2))
  have hy0 := Real.rpow_nonneg (norm_nonneg y) (-(s + 2))
  have hc : 0 ≤ (s + 3) * ‖x - y‖ := by positivity
  rcases le_total ‖y‖ ‖x‖ with h | h
  · have := rieszForce_sub_le_of_le hs hy h
    nlinarith [mul_nonneg hc hx0]
  · have := rieszForce_sub_le_of_le hs hx h
    rw [norm_sub_rev, norm_sub_rev x y]
    have hc' : 0 ≤ (s + 3) * ‖y - x‖ := by positivity
    nlinarith [mul_nonneg hc' hy0]

end KineticRiesz.Impl.LaneG.Perturb
