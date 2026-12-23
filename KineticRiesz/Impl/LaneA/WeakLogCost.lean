module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Lipschitz
public import KineticRiesz.Impl.LaneA.WeakEnvelope

/-! Capped logarithmic costs with independent height and slope. For one
fixed test choose the slope after the height. This removes the need to pass
to a weak limit of transport plans. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
variable {X : Type*} [PseudoMetricSpace X] {a b : ℝ}

def lc (a b : ℝ) (x y : X) := min 1 (a * Real.log (1 + b * dist x y))

theorem lc_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : X) : 0 ≤ lc a b x y :=
  le_min zero_le_one (mul_nonneg ha (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))

theorem lc_lip (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : X) :
    lc a b x y ≤ (a*b) * dist x y := by
  rw [mul_assoc]
  refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ ha)
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + b * dist x y by positivity)]

theorem lc_cost (ha : 0 ≤ a) (hb : 0 ≤ b) : Cost (lc a b (X := X)) := by
  refine ⟨fun x => by simp [lc], lc_pos ha hb, fun x y => by rw [lc,lc,dist_comm x y], ?_⟩
  intro x y z
  by_cases hxy : 1 ≤ a * Real.log (1 + b * dist x y)
  · exact (min_le_left _ _).trans ((le_of_eq (min_eq_left hxy).symm).trans
      (le_add_of_nonneg_right (lc_pos ha hb y z)))
  by_cases hyz : 1 ≤ a * Real.log (1 + b * dist y z)
  · exact (min_le_left _ _).trans ((le_of_eq (min_eq_left hyz).symm).trans
      (le_add_of_nonneg_left (lc_pos ha hb x y)))
  unfold lc
  rw [min_eq_right (not_le.mp hxy).le,min_eq_right (not_le.mp hyz).le, ← mul_add]
  refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ ha)
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  have hp := mul_le_mul_of_nonneg_left (dist_triangle x y z) hb
  nlinarith [show 0 ≤ (b * dist x y) * (b * dist y z) by positivity]

theorem lc_distortion (ha : 0 ≤ a) (hb : 0 ≤ b) (F : X → X) (x y : X)
    {r : ℝ} (hr : 0 ≤ r)
    (h : dist (F x) (F y) ≤ (1 + r) * dist x y) :
    lc a b (F x) (F y) ≤ lc a b x y + a * r := by
  by_cases hxy : 1 ≤ a * Real.log (1 + b * dist x y)
  · exact (min_le_left _ _).trans ((le_of_eq (min_eq_left hxy).symm).trans
      (le_add_of_nonneg_right (by positivity)))
  unfold lc
  rw [min_eq_right (not_le.mp hxy).le,← mul_add]
  refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ ha)
  refine le_trans ?_ (add_le_add_right (show Real.log (1+r) ≤ r from by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + r by positivity)]) _)
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h hb]

theorem lc_majorizes (ha : 0 < a) (M : ℝ) (hM : 0 ≤ M) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x y : X, min (M * dist x y) 1 ≤ lc a b x y := by
  let r := Real.exp (1/a)
  have hr : 1 ≤ r := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨(r-1)*M,mul_nonneg (sub_nonneg.mpr hr) hM,?_⟩
  intro x y
  let w := min (M * dist x y) 1
  have hw : 0 ≤ w := le_min (by positivity) zero_le_one
  have hw' : w ≤ 1 := min_le_right _ _
  have hx : w ≤ M * dist x y := min_le_left _ _
  have h1 : w • Real.log r + (1-w) • Real.log 1 ≤ Real.log (w • r + (1-w) • (1 : ℝ)) :=
    strictConcaveOn_log_Ioi.concaveOn.2 (show r ∈ Ioi (0:ℝ) from lt_of_lt_of_le zero_lt_one hr)
      (show (1:ℝ) ∈ Ioi (0:ℝ) from zero_lt_one) hw (sub_nonneg.mpr hw') (by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero, add_zero] at h1
  refine le_min hw' ?_
  calc
    w = a * (w * Real.log r) := by unfold r; rw [Real.log_exp]; field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      refine h1.trans (Real.log_le_log ?_ ?_)
      · nlinarith [mul_nonneg hw (sub_nonneg.mpr hr)]
      · nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr)]

theorem lc_test_lip (ha : 0 ≤ a) (hb : 0 ≤ b) {φ : X → ℝ} (h : Test (lc a b) φ) :
    LipschitzWith ⟨a*b,mul_nonneg ha hb⟩ φ := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, abs_le]
  refine ⟨?_,(h.diff x y).trans (lc_lip ha hb x y)⟩
  change -(a*b * dist x y) ≤ _
  rw [neg_le,neg_sub,dist_comm]
  exact (h.diff y x).trans (lc_lip ha hb y x)

end KineticRiesz.Impl.LaneA.WeakEnvelope
