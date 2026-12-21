module
public import KineticRiesz.Impl.LaneA.GlobalLog
public import KineticRiesz.Impl.LaneA.WeakLengthDeriv
public import KineticRiesz.Impl.LaneA.WeakTimeRoll
public import KineticRiesz.Impl.LaneA.WeakControl
public import KineticRiesz.Impl.LaneA.LemEstPicFlow
public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Impl.LaneA.LemEstPicFix
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {R : ℝ} {e : Z d → Z d}

variable {S : ℝ} {b a₁ : ℝ → ℝ}


open LemEstPicClass
variable {B M : ℝ}


open KineticRiesz.LaneE
variable {Y Y' : ℝ → ℝ → Z d → Z d}

variable {C D J : ℝ} {g : Z d → ℝ}
open KineticRiesz.Impl.LaneA.ForceC1

variable {H : ℝ}

variable {N : ℝ}

variable {c r : ℝ}

def smoothLog (c r : ℝ) (x : E 2) : E 2 :=
  c • (((max r ‖x‖)^2)⁻¹ • x)

theorem smoothLog_off (c : ℝ) {x : E 2} (hx : r ≤ ‖x‖) :
    smoothLog c r x = c • rieszForce 0 x := by
  simp [smoothLog,max_eq_right hx,rieszForce]

theorem smoothLog_unit (hr : 0 < r) (x : E 2) :
    ‖smoothLog c r x‖ ≤ |c| / r := by
  let a := max r ‖x‖
  have ha : 0 < a := hr.trans_le (le_max_left _ _)
  unfold smoothLog
  rw [norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < (a^2)⁻¹ by positivity),
    div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  change (a^2)⁻¹ * ‖x‖ ≤ _
  rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv,le_div_iff₀ hr]
  exact (mul_le_mul (show ‖x‖ ≤ a from le_max_right _ _) (show r ≤ a from le_max_left _ _)
    hr.le ha.le).trans_eq (sq _).symm

theorem smoothLog_order (hr : 0 < r) (x y : E 2) (h : ‖x‖ ≤ ‖y‖) :
    ‖smoothLog c r x - smoothLog c r y‖ ≤ 3 * |c| / r^2 * ‖x-y‖ := by
  let a := max r ‖x‖
  let b := max r ‖y‖
  have hra : r ≤ a := le_max_left _ _
  have ha : 0 < a := hr.trans_le hra
  have hab : a ≤ b := max_le_max le_rfl h
  have hb := ha.trans_le hab
  have hgap : b-a ≤ ‖x-y‖ := by
    rw [sub_le_iff_le_add]
    apply max_le
    · exact hra.trans (le_add_of_nonneg_left (norm_nonneg _))
    · have he := norm_sub_norm_le y x
      rw [norm_sub_rev] at he
      exact (sub_le_iff_le_add.mp he).trans (add_le_add le_rfl (le_max_right _ _))
  have hh : 0 ≤ (a^2)⁻¹ - (b^2)⁻¹ :=
    sub_nonneg.mpr (by simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hab 2))
  have hi : ((a^2)⁻¹ - (b^2)⁻¹) * ‖y‖ ≤ 2*‖x-y‖/a^2 := by
    apply (mul_le_mul_of_nonneg_left (show ‖y‖ ≤ b from le_max_right _ _) hh).trans
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hgap hb.le, sq_nonneg (b-a)]
  have hj : (a^2)⁻¹ * ‖x-y‖ + ((a^2)⁻¹ - (b^2)⁻¹) * ‖y‖ ≤ 3/r^2 * ‖x-y‖ := by
    apply (add_le_add le_rfl hi).trans
    rw [show (a^2)⁻¹ * ‖x-y‖ + 2 * ‖x-y‖ / a^2 = 3 / a^2 * ‖x-y‖ by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
      (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hra 2)) (norm_nonneg _)
  unfold smoothLog
  rw [← smul_sub,norm_smul,Real.norm_eq_abs]
  change |c| * ‖(a^2)⁻¹ • x - (b^2)⁻¹ • y‖ ≤ _
  rw [show (a^2)⁻¹ • x - (b^2)⁻¹ • y =
    (a^2)⁻¹ • (x-y) + ((a^2)⁻¹-(b^2)⁻¹) • y by rw [smul_sub,sub_smul];abel]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hh,
    abs_of_pos (show 0 < (a^2)⁻¹ by positivity)]
  exact (mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans_eq (by ring)

theorem smoothLog_lip (hr : 0 < r) (x y : E 2) :
    ‖smoothLog c r x - smoothLog c r y‖ ≤ 3 * |c| / r^2 * ‖x-y‖ := by
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact smoothLog_order hr x y h
  · rw [norm_sub_rev,norm_sub_rev x y];exact smoothLog_order hr y x h

end KineticRiesz.Impl.LaneA.WeakEnvelope
