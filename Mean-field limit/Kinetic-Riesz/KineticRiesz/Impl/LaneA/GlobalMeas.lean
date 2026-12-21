module
public import KineticRiesz.Impl.LaneA.GlobalInts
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

theorem FlowData.pair_int (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (ht : T ∈ Icc 0 S) :
    Integrable (fun p : ℝ × PZ d => sizePair s Φ p.1 p.2)
      ((volume.restrict (Icc 0 T)).prod (μ₀.prod μ₀)) ∧
    Integrable (fun p : ℝ × PZ d => work s Φ p.1 p.2)
      ((volume.restrict (Icc 0 T)).prod (μ₀.prod μ₀)) := by
  let _ := h.prob
  let m := (volume.restrict (Icc 0 T)).prod (μ₀.prod μ₀)
  have hc (e : PZ d → Z d) (he : Continuous e) :
      AEMeasurable (fun p : ℝ × PZ d => Φ p.1 (e p.2)) m := by
    unfold m
    rw [Measure.restrict_prod_eq_prod_univ]
    have h1 : ContinuousOn (fun p : ℝ × PZ d => Φ p.1 (e p.2)) (Icc 0 T ×ˢ univ) :=
      h.joint.comp (continuous_fst.prodMk (he.comp continuous_snd)).continuousOn
        (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans ht.2⟩,mem_univ _⟩)
    exact (h1.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)).aemeasurable
  have hu : AEMeasurable (fun p : ℝ × PZ d => V Φ p.1 p.2.1) m :=
    measurable_snd.comp_aemeasurable (hc _ continuous_fst)
  have hk : Measurable (rieszForce (d:=d) s) := by unfold rieszForce;fun_prop
  have hf : AEMeasurable (fun p : ℝ × PZ d => rieszForce s (sep Φ p.1 p.2)) m :=
    hk.comp_aemeasurable ((measurable_fst.comp_aemeasurable (hc _ continuous_fst)).sub
      (measurable_fst.comp_aemeasurable (hc _ continuous_snd)))
  have hm : AEStronglyMeasurable (fun p : ℝ × PZ d => sizePair s Φ p.1 p.2) m :=
    (hf.norm.mul hu.norm).aestronglyMeasurable
  obtain ⟨D,hb⟩ := h.size_nonuniform hs hd
  have hi := (prod_dom hm (fun p => by unfold sizePair;positivity) (integrable_const D)
    ((ae_restrict_mem measurableSet_Icc).mono fun t hu' => hb t ⟨hu'.1,hu'.2.trans ht.2⟩)).1
  exact ⟨hi,hi.mono' (hu.inner hf).aestronglyMeasurable (ae_of_all _ fun p => work_le _ _ _ _)⟩

theorem pair_motion (s : ℝ) (Φ : ℝ → Z d → Z d) (t : ℝ) (p : PZ d) :
    ‖rieszForce s (sep Φ t p)‖ * ‖V Φ t p.1 - V Φ t p.2‖ ≤
      sizePair s Φ t p + sizePair s Φ t p.swap ∧
    -inner ℝ (rieszForce s (sep Φ t p)) (V Φ t p.1 - V Φ t p.2) =
      -(work s Φ t p + work s Φ t p.swap) := by
  have hk : rieszForce s (sep Φ t p.swap) = -rieszForce s (sep Φ t p) := by
    rw [show sep Φ t p.swap = -sep Φ t p from by simp [sep,neg_sub]]
    simp [rieszForce]
  unfold work sizePair
  rw [hk,norm_neg,←mul_add,inner_sub_right,inner_neg_right,
    real_inner_comm (rieszForce s (sep Φ t p)),real_inner_comm (rieszForce s (sep Φ t p))]
  exact ⟨mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _),by rw [sub_eq_add_neg];rfl⟩

end KineticRiesz.Impl.LaneA.WeakEnvelope
