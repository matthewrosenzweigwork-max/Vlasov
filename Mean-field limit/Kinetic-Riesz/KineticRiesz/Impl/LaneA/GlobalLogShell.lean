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

variable {ζ : Measure (E 2)} [IsProbabilityMeasure ζ]

def disc := volume.real (ball (0 : E 2) 1)

theorem disc_nn : 0 ≤ disc := measureReal_nonneg

omit [IsProbabilityMeasure ζ] in
theorem measure_disc (hζ : ζ ≤ ENNReal.ofReal C • volume) (hC : 0 ≤ C)
    (hr : 0 < r) (x : E 2) :
    ζ.real (ball x r) ≤ C * r^2 * disc := by
  have h := hζ (ball x r)
  rw [Measure.smul_apply,smul_eq_mul, Measure.addHaar_ball volume x hr.le] at h
  have h2 : Module.finrank ℝ (E 2) = 2 := by simp [E]
  rw [h2] at h
  have h0 : ENNReal.ofReal C * (ENNReal.ofReal (r^2) * (volume : Measure (E 2)) (ball 0 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
  have h1 := ENNReal.toReal_mono h0 h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (sq_nonneg _), ← mul_assoc] at h1
  exact h1

def potential (c r : ℝ) (ζ : Measure (E 2)) (x : E 2) :=
  ∫ y, smoothLog c r (x-y) ∂ζ

theorem smoothLog_int (hr : 0 < r) (x : E 2) :
    Integrable (fun y => smoothLog c r (x-y)) ζ := by
  apply (integrable_const (|c|/r)).mono'
  · have hs : LipschitzWith (3 * |c| / r^2).toNNReal (smoothLog c r) := by
      refine LipschitzWith.of_dist_le' fun x y => ?_
      rw [dist_eq_norm,dist_eq_norm]; exact smoothLog_lip hr x y
    exact (hs.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact ae_of_all _ fun _ => smoothLog_unit hr _

theorem shell_log (hr : 0 < r) (hζ : ζ ≤ ENNReal.ofReal C • volume) (hC : 0 ≤ C)
    (x y : E 2) :
    ‖(potential c (r/2) ζ x - potential c (r/2) ζ y) -
      (potential c r ζ x - potential c r ζ y)‖ ≤ 30 * |c| * C * disc * ‖x-y‖ := by
  have h2 : 0 < r/2 := by positivity
  let V := ball x r ∪ ball y r
  let g := fun z => (smoothLog c (r/2) (x-z) - smoothLog c (r/2) (y-z)) -
    (smoothLog c r (x-z) - smoothLog c r (y-z))
  have h0 : ∀ z, z ∉ V → g z = 0 := by
    intro z hz
    have hv (u) (h : z ∉ ball u r) : r ≤ ‖u-z‖ := by
      rwa [norm_sub_rev,← dist_eq_norm,← not_lt,← mem_ball]
    have hx := hv x (fun h => hz (Or.inl h))
    have hy := hv y (fun h => hz (Or.inr h))
    unfold g
    rw [smoothLog_off c ((half_le_self hr.le).trans hx),
      smoothLog_off c ((half_le_self hr.le).trans hy),smoothLog_off c hx, smoothLog_off c hy, sub_self]
  have hg : ∀ z, ‖g z‖ ≤ 15 * |c| / r^2 * ‖x-y‖ := by
    intro z
    apply (norm_sub_le _ _).trans
    apply (add_le_add (smoothLog_lip h2 (x-z) (y-z)) (smoothLog_lip hr (x-z) (y-z))).trans
    rw [sub_sub_sub_cancel_right]
    exact le_of_eq (by field_simp;ring)
  have hm : ζ.real V ≤ 2 * (C * r^2 * disc) := by
    rw [two_mul];exact (measureReal_union_le _ _).trans
      (add_le_add (measure_disc hζ hC hr x) (measure_disc hζ hC hr y))
  unfold potential
  rw [← integral_sub (smoothLog_int h2 x) (smoothLog_int h2 y),
      ← integral_sub (smoothLog_int hr x) (smoothLog_int hr y),
      ← integral_sub ((smoothLog_int h2 x).sub' (smoothLog_int h2 y))
        ((smoothLog_int hr x).sub' (smoothLog_int hr y))]
  change ‖∫ z, g z ∂ζ‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have h := norm_integral_le_of_norm_le_const (ae_of_all (ζ.restrict V) hg)
  rw [Measure.real_def,Measure.restrict_apply_univ] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans
  exact le_of_eq (by field_simp;ring)

theorem cutoff_log (hζ : ζ ≤ ENNReal.ofReal C • volume) (hC : 0 ≤ C)
    (n : ℕ) (x y : E 2) :
    ‖potential c ((1/2)^n) ζ x - potential c ((1/2)^n) ζ y‖ ≤
      (3 * |c| + n * (30 * |c| * C * disc)) * ‖x-y‖ := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul,add_zero]
    unfold potential
    rw [← integral_sub (smoothLog_int one_pos x) (smoothLog_int one_pos y)]
    have hi : ∀ z, ‖smoothLog c 1 (x-z) - smoothLog c 1 (y-z)‖ ≤ 3 * |c| * ‖x-y‖ := by
      intro z; simpa [sub_sub_sub_cancel_right] using smoothLog_lip (c := c) one_pos (x-z) (y-z)
    simpa using norm_integral_le_of_norm_le_const (ae_of_all ζ hi)
  | succ n ih =>
    rw [pow_succ, ← mul_div_assoc,mul_one]
    apply (norm_le_norm_sub_add _ _).trans
    apply (add_le_add (shell_log (c:=c) (show 0 < (1/2:ℝ)^n by positivity) hζ hC x y) ih).trans
    push_cast
    exact le_of_eq (by ring)

end KineticRiesz.Impl.LaneA.WeakEnvelope
