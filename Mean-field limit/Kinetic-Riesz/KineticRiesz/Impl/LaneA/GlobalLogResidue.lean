module
public import KineticRiesz.Impl.LaneA.GlobalLogCut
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

def residueLog (c r : ℝ) (x : E 2) : E 2 := c • rieszForce 0 x - smoothLog c r x

theorem residueLog_meas (c r : ℝ) : Measurable (residueLog c r) := by
  unfold residueLog smoothLog rieszForce
  fun_prop

theorem residueLog_scale (hr : 0 < r) (x : E 2) :
    residueLog c r (r • x) = r⁻¹ • residueLog c 1 x := by
  simp only [residueLog, smoothLog, rieszForce, zero_add, Real.rpow_two, norm_smul,
    Real.norm_of_nonneg hr.le, smul_sub, smul_smul,
    show max r (r * ‖x‖) = r * max 1 ‖x‖ from by rw [mul_max_of_nonneg _ _ hr.le,mul_one]]
  congr 2 <;> field_simp

theorem residueLog_L1 (hr : 0 < r) : Integrable (residueLog c r) := by
  have h2 : Module.finrank ℝ (E 2) = 2 := by simp [E]
  have hi : IntegrableOn (fun x : E 2 => c • rieszForce 0 x) (ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (by rw [h2]; norm_num) (C:=|c|) (α:=1)
      (by rw [h2]; norm_num) (ae_of_all _ fun x => ?_)
      (by unfold rieszForce; fun_prop)
    simp only [norm_smul,Real.norm_eq_abs,rieszForce,zero_add,Real.rpow_two,
      abs_inv, abs_pow,abs_norm,Real.rpow_neg_one]
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    exact le_of_eq (by field_simp)
  have hb : IsFiniteMeasure (volume.restrict (ball (0:E 2) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hd : IntegrableOn (smoothLog c r) (ball 0 r) :=
    (integrable_const (|c|/r)).mono' (by unfold smoothLog;fun_prop)
      (ae_of_all _ fun x => smoothLog_unit hr x)
  have hs : IntegrableOn (residueLog c r) (ball 0 r) := hi.sub hd
  apply (hs.integrable_indicator measurableSet_ball).congr
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ ball (0:E 2) r
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx, residueLog, smoothLog_off c (show r ≤ ‖x‖ from by
      simpa [mem_ball] using hx),sub_self]

theorem residueLog_size (hr : 0 < r) :
    (∫ x, ‖residueLog c r x‖) = r * ∫ x, ‖residueLog c 1 x‖ := by
  have h := Measure.integral_comp_smul_of_nonneg volume (fun x => ‖residueLog c r x‖) r (hR:=hr.le)
  simp only [residueLog_scale hr,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,
    show Module.finrank ℝ (E 2) = 2 from by simp [E],smul_eq_mul,integral_const_mul] at h
  field_simp at h
  linarith

end KineticRiesz.Impl.LaneA.WeakEnvelope
