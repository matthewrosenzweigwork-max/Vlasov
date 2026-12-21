module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
set_option autoImplicit false
@[expose] public section
noncomputable section
open Set Metric
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def hazard (s : ℝ) (x : X) := 1 + ‖x‖ ^ (-(s+2))

omit [NormedSpace ℝ X] in
theorem hazard_ge (s : ℝ) (x : X) : 1 ≤ hazard s x := by
  unfold hazard
  exact le_add_of_nonneg_right (by positivity)

omit [NormedSpace ℝ X] in
theorem hazard_nonneg (s : ℝ) (x : X) : 0 ≤ hazard s x := zero_le_one.trans (hazard_ge s x)

variable {s C : ℝ} {K : X → X}

omit [NormedSpace ℝ X] in
theorem kernel_onestep {x : X} (hx : x ≠ 0) (hc : 0 ≤ C)
    (h0 : (∀ y : X, 0 < ‖y‖ → ‖y‖ ≤ 1 → ‖K y‖ ≤ C * ‖y‖ ^ (-(1 + s))) ∧
      (∀ y : X, 1 ≤ ‖y‖ → ‖K y‖ ≤ C)) :
    ‖K x‖ ≤ C * hazard s x ∧ ‖K x‖ ≤ C * hazard s x * ‖x‖ := by
  have hxp := norm_pos_iff.mpr hx
  have hW := hazard_nonneg s x
  rcases le_total ‖x‖ 1 with hl|hl
  · have hx' := h0.1 x hxp hl
    rw [show -(1+s) = -(s+2)+1 by ring,Real.rpow_add hxp,Real.rpow_one] at hx'
    have hu : ‖K x‖ ≤ C * hazard s x * ‖x‖ := by
      rw [mul_assoc]
      exact hx'.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hxp.le) hc)
    exact ⟨hu.trans (mul_le_of_le_one_right (mul_nonneg hc hW) hl),hu⟩
  · have hu := (h0.2 x hl).trans (le_mul_of_one_le_right hc (hazard_ge s x))
    exact ⟨hu,hu.trans (le_mul_of_one_le_right (mul_nonneg hc hW) hl)⟩

theorem kernel_pair (hs : 0 ≤ s) (hc : 0 ≤ C)
    (hr : ∀ x ≠ 0, DifferentiableAt ℝ K x)
    (h0 : (∀ y : X, 0 < ‖y‖ → ‖y‖ ≤ 1 → ‖K y‖ ≤ C * ‖y‖ ^ (-(1 + s))) ∧
      (∀ y : X, 1 ≤ ‖y‖ → ‖K y‖ ≤ C))
    (h1 : (∀ y : X, 0 < ‖y‖ → ‖y‖ ≤ 1 → ‖fderiv ℝ K y‖ ≤ C * ‖y‖ ^ (-(s + 2))) ∧
      (∀ y : X, 1 ≤ ‖y‖ → ‖fderiv ℝ K y‖ ≤ C)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : X, x ≠ 0 → ‖K x‖ ≤ D * hazard s x ∧
      ∀ y : X, y ≠ 0 → ‖K y - K x‖ ≤ D * (hazard s x + hazard s y) * ‖y-x‖ := by
  let D := C * (3 + (2 : ℝ) ^ (s+2))
  have hp : 0 ≤ (2 : ℝ) ^ (s+2) := by positivity
  have hD : C ≤ D := le_mul_of_one_le_right hc (by linarith)
  refine ⟨D,hc.trans hD,?_⟩
  intro x hx
  have hw := hazard_nonneg s x
  have hK := kernel_onestep hx hc h0
  refine ⟨hK.1.trans (mul_le_mul_of_nonneg_right hD hw),?_⟩
  intro y hy
  have hw' := hazard_nonneg s y
  by_cases h : ‖y-x‖ ≤ ‖x‖ / 2
  · have hxp := norm_pos_iff.mpr hx
    have hn (z : X) (hz : z ∈ closedBall x (‖x‖ / 2)) : ‖x‖ / 2 ≤ ‖z‖ := by
      rw [mem_closedBall,dist_eq_norm_sub] at hz
      linarith [norm_sub_norm_le z x,neg_le_abs (‖z‖ - ‖x‖),abs_norm_sub_norm_le z x]
    have hb (z : X) (hz : z ∈ closedBall x (‖x‖ / 2)) :
        ‖fderiv ℝ K z‖ ≤ D * hazard s x := by
      have hz' := hn z hz
      rcases le_total ‖z‖ 1 with hl|hl
      · apply (h1.1 z (by linarith) hl).trans
        have he : ‖z‖ ^ (-(s+2)) ≤ (2 : ℝ) ^ (s+2) * ‖x‖ ^ (-(s+2)) := by
          apply (Real.rpow_le_rpow_of_nonpos (half_pos hxp) hz' (by linarith : -(s+2) ≤ 0)).trans_eq
          rw [Real.div_rpow hxp.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
            div_inv_eq_mul,mul_comm]
        apply (mul_le_mul_of_nonneg_left he hc).trans
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (show (0 : ℝ) ≤ 3 by norm_num)) hc)
          (le_add_of_nonneg_left zero_le_one) (by positivity) (hc.trans hD)
      · exact (h1.2 z hl).trans (hD.trans (le_mul_of_one_le_right (hc.trans hD) (hazard_ge s x)))
    have hd := (convex_closedBall x (‖x‖ / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hr z (norm_pos_iff.mp ((half_pos hxp).trans_le (hn z hz)))) hb
      (mem_closedBall_self (half_pos hxp).le)
      (show y ∈ closedBall x (‖x‖/2) by rwa [mem_closedBall,dist_eq_norm_sub])
    exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hw') (hc.trans hD)) (norm_nonneg _))
  · have hxy : ‖x‖ ≤ 3 * ‖y-x‖ := by linarith [norm_nonneg (y-x)]
    have hyx : ‖y‖ ≤ 3 * ‖y-x‖ := by linarith [norm_sub_norm_le y x]
    apply (norm_sub_le _ _).trans
    apply (add_le_add ((kernel_onestep hy hc h0).2.trans
      (mul_le_mul_of_nonneg_left hyx (mul_nonneg hc hw')))
      (hK.2.trans (mul_le_mul_of_nonneg_left hxy (mul_nonneg hc hw)))).trans
    have h3 : C * 3 ≤ D := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp) hc
    calc
      _ = C * 3 * (hazard s x + hazard s y) * ‖y-x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
        (add_nonneg hw hw')) (norm_nonneg _)

end KineticRiesz.Impl.LaneA.WeakEnvelope
