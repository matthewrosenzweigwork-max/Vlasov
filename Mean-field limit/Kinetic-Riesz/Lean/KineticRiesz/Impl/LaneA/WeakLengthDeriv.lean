module
public import KineticRiesz.Impl.LaneA.WeakShifted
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

theorem nonnegative_grad_zero {z : Z d} (h : ∀ z,0 ≤ g z) (hz : g z ≤ 0) :
    fderiv ℝ g z = 0 := by
  have hm : IsLocalMin g z := Filter.Eventually.of_forall fun x => hz.trans (h x)
  exact hm.fderiv_eq_zero

theorem length_derivatives (hw : IsAdmissibleWeight w) (hl : IsLengthAdmissible w f₀) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ z, f₀ z ≤ C*w z) ∧ (∀ z, ‖fderiv ℝ f₀ z‖ ≤ C*w z) ∧
      ∀ᵐ z, ‖fderiv ℝ (fderiv ℝ f₀) z‖ ≤ C*w z := by
  obtain ⟨A,hA⟩ := length_weight hw hl
  obtain ⟨a,C,⟨L,hL⟩,ha,hp,hf,hg,_⟩ := hl.2.2.2
  have hx : ∀ z, 0 < f₀ z → C * f₀ z ≤ C^2 * w z * a z ^ 2 := by
    intro z hz
    have ha0 := (hp z).2 hz
    have hh := hf z hz
    have hz' := hw.1 z
    have hc : 0 ≤ C := by
      by_contra! hh'
      exact not_lt_of_ge (hz.le.trans hh) (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos hh' hz') (sq_pos_of_pos ha0))
    exact (mul_le_mul_of_nonneg_left hh hc).trans (le_of_eq (by ring))
  have he : ∀ᵐ z, ‖fderiv ℝ f₀ z‖ ≤ C^2*w z*a z := by
    filter_upwards [hg] with z h
    have hz' := hw.1 z
    rcases le_or_gt (f₀ z) 0 with hz|hz
    · rw [nonnegative_grad_zero hl.1.1 hz,norm_zero]
      exact mul_nonneg (by positivity) (ha z).1
    apply le_of_mul_le_mul_left _ ((hp z).2 hz)
    apply (le_add_of_nonneg_right (mul_nonneg (sq_nonneg (a z)) (norm_nonneg (fderiv ℝ (fderiv ℝ f₀) z)))).trans
    exact ((h hz).trans (hx z hz)).trans (le_of_eq (by ring))
  have h₁ := (hl.2.1.continuous_fderiv one_ne_zero).norm
  have h₂ : Continuous (fun z => C^2*w z*a z) :=
    (continuous_const.mul hw.2.1.continuous).mul hL.continuous
  have ht := Measure.eq_of_ae_eq (he.mono (fun _ hz => min_eq_left hz)) (h₁.min h₂) h₁
  have hb : ∀ z, ‖fderiv ℝ f₀ z‖ ≤ C^2*w z*a z := fun z =>
    min_eq_left_iff.mp (congrFun ht z)
  let B := max (max A (C^2)) (C^2*2*(L:ℝ))
  have hb1 : C^2 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hb2 : A ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hb0 := (sq_nonneg _).trans hb1
  refine ⟨B,hb0,fun z => (hA z).trans (mul_le_mul_of_nonneg_right hb2 (hw.1 z).le),?_,?_⟩
  · intro z
    exact (hb z).trans ((mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hw.1 _).le)
      (ha z).2).trans (mul_le_mul_of_nonneg_right hb1 (hw.1 _).le))
  filter_upwards [hg] with z h
  have hwz := hw.1 z
  rcases le_or_gt (f₀ z) 0 with hz|hz
  · have ha0 := le_antisymm (not_lt.mp (mt (hp z).1 (not_lt.mpr hz))) (ha z).1
    apply norm_fderiv_le_of_lip' ℝ (mul_nonneg hb0 hwz.le)
    filter_upwards [hw.2.1.continuous.continuousAt.eventually
      (gt_mem_nhds (show w z < 2*w z by linarith))] with y hy
    rw [nonnegative_grad_zero hl.1.1 hz,sub_zero]
    have hy' : w y ≤ 2*w z := le_of_lt hy
    have hay : a y ≤ (L:ℝ)*‖y-z‖ := by
      simpa only [ha0,sub_zero,Real.norm_eq_abs,abs_of_nonneg (ha y).1] using
        hL.norm_sub_le y z
    calc
      _ ≤ _ := hb y
      _ ≤ C^2*(2*w z)*((L:ℝ)*‖y-z‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hy' (sq_nonneg _)) hay
          (ha y).1 (by positivity)
      _ = C^2*2*(L:ℝ)*w z*‖y-z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) hwz.le) (norm_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb1 hwz.le)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ((hp z).2 hz))
  exact (le_add_of_nonneg_left (mul_nonneg (ha z).1 (norm_nonneg (fderiv ℝ f₀ z)))).trans
    (((h hz).trans (hx z hz)).trans (le_of_eq (by ring)))

end KineticRiesz.Impl.LaneA.WeakEnvelope
