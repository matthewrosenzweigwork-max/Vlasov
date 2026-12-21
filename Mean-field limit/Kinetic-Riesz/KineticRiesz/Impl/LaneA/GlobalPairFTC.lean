module
public import KineticRiesz.Impl.LaneA.GlobalCut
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

theorem pair_ftc (hs : 0 < s) (ht : 0 ≤ T) {Y U : ℝ → E d}
    (hY : ContinuousOn Y (Icc 0 T)) (hU : ContinuousOn U (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt Y (U t) t)
    (hi : IntegrableOn (fun t => ‖rieszForce s (Y t)‖ * ‖U t‖) (Icc 0 T)) :
    (∫ t in Icc (0:ℝ) T, -inner ℝ (rieszForce s (Y t)) (U t)) =
      rieszPotential s (Y T) - rieszPotential s (Y 0) := by
  let H (n : ℕ) (t : ℝ) := fderiv ℝ (regG s n) (Y t) (U t)
  have hc (n) : ContinuousOn (H n) (Icc 0 T) :=
    ((regG_smooth n).continuous_fderiv one_ne_zero |>.comp_continuousOn hY).clm_apply hU
  have hftc (n : ℕ) : (∫ t in Icc (0:ℝ) T, H n t) =
      regG s n (Y T) - regG s n (Y 0) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht]
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f:=regG s n ∘ Y)
      ht ((regG_smooth _).continuous.comp_continuousOn hY) ?_
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 ((hc n).integrableOn_Icc))
    intro t ht'
    exact (((regG_smooth n).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (hd _ ht')).hasDerivWithinAt
  obtain ⟨C,_,hC⟩ := regG_bound (d:=d) hs
  have hlim : Tendsto (fun n => ∫ t in Icc (0:ℝ) T,H n t) atTop
      (𝓝 (∫ t in Icc (0:ℝ) T, -inner ℝ (rieszForce s (Y t)) (U t))) := by
    exact tendsto_integral_of_dominated_convergence (fun t => C * (‖rieszForce s (Y t)‖ * ‖U t‖))
      (fun n => (hc n).aestronglyMeasurable measurableSet_Icc) (hi.const_mul _)
      (fun n => ae_of_all _ fun t => hC n _ _)
      (ae_of_all _ fun t => tendsto_regG_der _ _ _)
  simp_rw [hftc] at hlim
  exact tendsto_nhds_unique hlim ((tendsto_regG hs _).sub (tendsto_regG hs _))

end KineticRiesz.Impl.LaneA.WeakEnvelope
