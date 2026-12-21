module
public import KineticRiesz.Impl.LaneA.GlobalNear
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

def sweep (s : ℝ) (Φ : ℝ → Z d → Z d) (u Δ : ℝ) (z₀ z : Z d) :=
  ∫⁻ t in Icc u (u+Δ), ‖rieszForce s (sep Φ t (z,z₀))‖ₑ

theorem FlowData.joint_sep (h : FlowData s c S μ₀ Φ M C)
    (hI : Icc u (u+Δ) ⊆ Icc 0 S) (ν : Measure (Z d)) [SFinite ν] (z₀ : Z d) :
    AEMeasurable (fun q : ℝ × Z d => sep Φ q.1 (q.2,z₀))
      ((volume.restrict (Icc u (u+Δ))).prod ν) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  have hx : ContinuousOn (fun q : ℝ × Z d => sep Φ q.1 (q.2,z₀))
      (Icc u (u+Δ) ×ˢ univ) :=
    (h.joint.fst.mono (fun _ hq => ⟨hI hq.1,hq.2⟩)).sub
      ((h.motion z₀).fst.comp continuous_fst.continuousOn (fun _ hq => hI hq.1))
  exact hx.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)

theorem FlowData.sweep_split (h : FlowData s c S μ₀ Φ M C)
    (hI : Icc u (u+Δ) ⊆ Icc 0 S) (R : ℝ) (z₀ : Z d) (G₀ : Set (Z d)) :
    (∫⁻ z in G₀, sweep s Φ u Δ z₀ z ∂μ₀) =
    (∫⁻ t in Icc u (u+Δ), ∫⁻ z in G₀,Knear s R (sep Φ t (z,z₀)) ∂μ₀) +
    (∫⁻ z in G₀, ∫⁻ t in Icc u (u+Δ), Kfar s R (sep Φ t (z,z₀)) ∂volume ∂μ₀) := by
  let _ := h.prob
  let m := (volume.restrict (Icc u (u+Δ))).prod (μ₀.restrict G₀)
  let e (q : ℝ × Z d) := sep Φ q.1 (q.2,z₀)
  let a (q) := Knear s R (e q)
  let b (q) := Kfar s R (e q)
  have he := h.joint_sep hI (μ₀.restrict G₀) z₀
  have ha : AEMeasurable a m := meas_Knear.comp_aemeasurable he
  have hb : AEMeasurable b m := meas_Kfar.comp_aemeasurable he
  have hx (q) : ‖rieszForce s (e q)‖ₑ = a q + b q := by
    unfold a b Knear Kfar
    by_cases hy : e q ∈ ball (0:E d) R <;> simp [hy]
  calc
    _ = ∫⁻ q,a q+b q ∂m := by
      rw [lintegral_prod_symm (fun q => a q + b q) (ha.add hb)]
      simp_rw [←hx];rfl
    _ = _ := by
      rw [lintegral_add_left' ha _,lintegral_prod _ ha,lintegral_prod_symm _ hb]

theorem FlowData.sweep_near (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (hI : Icc u (u+Δ) ⊆ Icc 0 S)
    (hΔ : 0 ≤ Δ) (hW : 1 ≤ W) (hA : 2 ≤ A)
    (hstop : ∀ t ∈ Icc u (u+Δ), ∀ z, ‖V Φ t z - V Φ u z‖ ≤ 1)
    (ha : ∀ z, ‖V Φ u z-z.2‖ ≤ A-2)
    (hg : ∀ z ∈ G₀,min ‖V Φ u z‖ ‖V Φ u z - v‖ < 2*W)
    (hR : 0 < R) (z₀ : Z d) :
    (∫⁻ t in Icc u (u+Δ), ∫⁻ z in G₀,Knear s R (sep Φ t (z,z₀)) ∂μ₀) ≤
      ENNReal.ofReal (ballCoef d s M C * ((Δ * min W A ^ d) * R ^ ((d:ℝ)-1-s))) := by
  apply (setLIntegral_mono' measurableSet_Icc
    (fun t ht => h.near hs hd (hI ht) hW hA (hstop _ ht) ha hg hR z₀)).trans
  rw [setLIntegral_const,Real.volume_Icc,add_sub_cancel_left, mul_comm _ (ENNReal.ofReal Δ),
    ← ENNReal.ofReal_mul hΔ]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end KineticRiesz.Impl.LaneA.WeakEnvelope
