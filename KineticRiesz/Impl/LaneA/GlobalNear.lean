module
public import KineticRiesz.Impl.LaneA.GlobalGroup
public import KineticRiesz.Impl.LaneI.X7gGP6u
public import KineticRiesz.Impl.LaneD.X7gCut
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

variable {μ₀ : Measure (Z d)} {A P : ℝ}

open KineticRiesz.Impl.LaneE.SingIBP
open KineticRiesz.Impl.LaneD.X7g

variable {q : ℝ}

variable {u Δ W : ℝ}
open KineticRiesz.Impl.LaneK.X7gGP4c
open KineticRiesz.Impl.LaneI.X7gGP5b
open KineticRiesz.Impl.LaneI.X7gGP5d


variable {G₀ : Set (Z d)} {v : E d} {z₀ : Z d}
def ballCoef (d : ℕ) (s M C : ℝ) : ℝ :=
  capD d M C * (∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ).toReal

def Knear (s R : ℝ) (x : E d) := (ball (0 : E d) R).indicator (fun y => ‖rieszForce s y‖ₑ) x
def Kfar (s R : ℝ) (x : E d) := (ball (0 : E d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ) x

theorem meas_Knear : Measurable (Knear (d:=d) s R) :=
  (show Measurable (rieszForce (d:=d) s) by unfold rieszForce;fun_prop).enorm.indicator measurableSet_ball

theorem meas_Kfar : Measurable (Kfar (d:=d) s R) :=
  (show Measurable (rieszForce (d:=d) s) by unfold rieszForce;fun_prop).enorm.indicator measurableSet_ball.compl

theorem FlowData.near (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (ht : t ∈ Icc 0 S) (hW : 1 ≤ W) (hA : 2 ≤ A)
    (hstop : ∀ z, ‖V Φ t z - V Φ u z‖ ≤ 1)
    (ha : ∀ z, ‖V Φ u z-z.2‖ ≤ A-2)
    (hg : ∀ z ∈ G₀,min ‖V Φ u z‖ ‖V Φ u z - v‖ < 2*W)
    (hR : 0 < R) (z₀ : Z d) :
    (∫⁻ z in G₀, Knear s R (sep Φ t (z,z₀)) ∂μ₀) ≤
      ENNReal.ofReal (ballCoef d s M C * (min W A ^ d * R ^ ((d:ℝ)-1-s))) := by
  let f (x : E d) := Knear s R (x-X Φ t z₀)
  have hm : Measurable f := meas_Knear.comp (measurable_id.sub measurable_const)
  have hi := lintegral_unitBall_rieszForce_lt_top (d:=d) hs.le hd
  have hC : 0 ≤ capD d M C := (zero_le_one.trans h.cc).trans (le_max_left _ _)
  have hX : 0 ≤ min W A ^ d := pow_nonneg (le_min (by linarith) (by linarith)) d
  have hf : ∫⁻ x,f x = ENNReal.ofReal (R ^ ((d:ℝ)-1-s)) *
      ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ := by
    rw [← lintegral_ball_rieszForce hR,← lintegral_indicator measurableSet_ball]
    simp only [f,sub_eq_add_neg]
    exact lintegral_add_right_eq_self _ _
  change (∫⁻ z,f (X Φ t z) ∂μ₀.restrict G₀) ≤ _
  rw [← lintegral_map hm (show Measurable (X Φ t) from (h.mp _ ht).measurable.fst)]
  apply (lintegral_mono' (h.group_cap ht hW hA hstop ha hg) (le_refl f)).trans
  rw [lintegral_smul_measure,smul_eq_mul,hf,ballCoef,
    ENNReal.ofReal_mul hC,ENNReal.ofReal_mul (mul_nonneg hC ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hX,ENNReal.ofReal_toReal hi.ne]
  exact le_of_eq (by ring)

theorem FlowData.mass (h : FlowData s c S μ₀ Φ M C) (ht : u ∈ Icc 0 S)
    (hD : (∫ z, ‖V Φ u z‖ ^ 2 ∂μ₀) ≤ D)
    (hW : 0 < W) (hm : MeasurableSet G₀) (hg : ∀ z ∈ G₀,W ≤ ‖V Φ u z‖) :
    μ₀ G₀ ≤ ENNReal.ofReal (D / W^2) := by
  let _ := h.prob
  obtain ⟨_,hv⟩ := h.vmom
  have hi := (hv u ht).1
  have hh : μ₀.real G₀ * W^2 ≤ D := by
    rw [← smul_eq_mul,← setIntegral_const]
    apply (integral_mono_ae (integrable_const _) hi.integrableOn
      ((ae_restrict_mem hm).mono fun z hz => pow_le_pow_left₀ hW.le (hg _ hz) 2)).trans
    exact (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)).trans hD
  have hx := ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mpr hh)
  rwa [ofReal_measureReal] at hx

end KineticRiesz.Impl.LaneA.WeakEnvelope
