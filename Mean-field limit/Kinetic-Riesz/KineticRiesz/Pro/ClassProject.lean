module
public import KineticRiesz.Pro.ClassRound

/-! Smooth sampling of deformations with simultaneous bounds on all
finite label projections. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal Pointwise
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF

variable {d q n N k m : ℕ} {side : Fin n → Fin q → ℕ}
attribute [local instance] phaseHaar configHaar
variable (e : Fin N ≃ Vertex side)

def width (d n N k m : ℕ) (t : ℝ) :=
  pad (finrank ℝ (Config d N)) * t / (1 + liftCost n k m)

def projectCost (d n N k m : ℕ) (t : ℝ) :=
  ENNReal.ofReal (Real.exp 2) / volume (ball (0 : Config d k) (width d n N k m t))
 
lemma liftCost_nn : 0 ≤ liftCost n k m := by unfold liftCost cost; positivity

lemma width_pos {t : ℝ} (ht : 0 < t) : 0 < width d n N k m t := by
  have := liftCost_nn (n := n) (k := k) (m := m)
  exact div_pos (mul_pos (pad_pos _) ht) (by positivity)

lemma projectCost_ne_top {t : ℝ} (ht : 0 < t) : projectCost d n N k m t ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.ofReal_ne_top (measure_ball_pos volume _ (width_pos ht)).ne'

theorem projection_bound {t : ℝ} {f : Config d N → ℝ}
    (hf : GoodNoise e t f) (ht : 0 < t) (hS : ∀ i l, 0 < side i l) (hm0 : 0 < m)
    (hm : ∀ i l, side i l ≤ m) (b : Fin k ↪ Fin N) :
    (configMeas f).map (fun U j => U (b j)) ≤
      projectCost d n N k m t • (volume : Measure (Config d k)) := by
  let R := width d n N k m t
  let r := pad (finrank ℝ (Config d N))
  let A := {x : Config d N | gauge e x < (1+r)*t}
  let D := {x : Config d N | gauge e x ≤ (1+2*r)*t}
  let V := volume {x : Config d N | gauge e x ≤ t}
  let W := volume (ball (0:Config d k) R)
  let P := fun U : Config d N => fun j => U (b j)
  have hp : Measurable P := measurable_pi_iff.mpr fun j => measurable_pi_apply _
  have hD : MeasurableSet D := (gauge_compact e hS _).measurableSet
  have hlift (y : Config d k) (hy : ‖y‖ < R) : ∃ w : Config d N, P w = y ∧ ∀ x ∈ A, x + w ∈ D := by
    obtain ⟨w,hw,hb⟩ := lift_exists e hS hm0 hm b y
    refine ⟨w,funext hb,fun x hx => ?_⟩
    have h0 : 0 < 1 + liftCost n k m := add_pos_of_pos_of_nonneg one_pos liftCost_nn
    have hy' : ‖y‖ * (1 + liftCost n k m) < r*t := (lt_div_iff₀ h0).mp hy
    refine (gauge_add e x w).trans ?_
    change gauge e x < (1+r)*t at hx
    linarith [norm_nonneg y]
  have hV0 : V ≠ 0 := (gauge_pos e ht).ne'
  have hV : V ≠ ⊤ := (gauge_compact e hS t).measure_lt_top.ne
  have hW0 : W ≠ 0 := (measure_ball_pos volume _ (width_pos ht)).ne'
  have hW : W ≠ ⊤ := measure_ball_lt_top.ne
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.map_apply hp hB, Measure.smul_apply, smul_eq_mul]
  change configMeas f (P ⁻¹' B) ≤ ENNReal.ofReal (Real.exp 2) / W * volume B
  rw [div_eq_mul_inv,mul_right_comm _ W⁻¹ _,← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hW0) (Or.inl hW)]
  apply (ENNReal.mul_le_mul_iff_left hV0 hV).mp
  rw [mul_right_comm _ W V]
  have h₁ := goodNoise_bound e hf (P ⁻¹' B) (hp hB)
  have h₂ := slice_bound volume volume hD hp (fun _ _ => rfl) hlift hB
  refine ((mul_le_mul_left h₁ W).trans h₂).trans ?_
  refine (mul_le_mul_right (large_ball_vol volume (gauge e) (gauge_smul e) t) _).trans_eq ?_
  unfold V
  ac_rfl

end KineticRiesz.Pro.Class
