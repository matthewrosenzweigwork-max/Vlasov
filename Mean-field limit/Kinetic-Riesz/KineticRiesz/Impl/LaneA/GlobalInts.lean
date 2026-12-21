module
public import KineticRiesz.Impl.LaneA.GlobalMom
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

theorem prod_dom {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} {ν : Measure β} [SFinite m] [SFinite ν] {F : α × β → ℝ} {b : α → ℝ}
    (hm : AEStronglyMeasurable F (m.prod ν)) (hp : ∀ p, 0 ≤ F p)
    (hi : Integrable b m)
    (h : ∀ᵐ x ∂m, Integrable (fun y => F (x,y)) ν ∧ (∫ y,F (x,y) ∂ν) ≤ b x) :
    Integrable F (m.prod ν) ∧ (∫ p,F p ∂m.prod ν) ≤ ∫ x,b x ∂m := by
  have h1 : Integrable (fun x => ∫ y,F (x,y) ∂ν) m := by
    refine hi.mono' hm.integral_prod_right' ?_
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => hp _))]
    exact hx.2
  have h2 : Integrable F (m.prod ν) := by
    rw [integrable_prod_iff hm]
    refine ⟨h.mono fun _ hx => hx.1,?_⟩
    simp_rw [Real.norm_of_nonneg (hp _)]
    exact h1
  refine ⟨h2,?_⟩
  rw [integral_prod _ h2]
  exact integral_mono_ae h1 hi (h.mono fun _ hx => hx.2)

theorem FlowData.pot_int (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s < (d:ℝ)) (ht : t ∈ Icc 0 S) :
    Integrable (pot s Φ t) (μ₀.prod μ₀) := by
  let _ := h.prob
  obtain ⟨B,_,hb⟩ := h.powers hs hd
  have hx : Measurable (X Φ t) := (h.mp _ ht).measurable.fst
  have hm : Measurable (fun p : PZ d => ‖sep Φ t p‖ ^ (-s)) :=
    ((hx.comp measurable_fst).sub (hx.comp measurable_snd)).norm.pow_const _
  have hi := (prod_dom (m:=μ₀) (ν:=μ₀) hm.aestronglyMeasurable
    (fun p => by positivity) (integrable_const B) (ae_of_all _ fun z => hb _ ht (X Φ t z))).1
  unfold pot rieszPotential
  simp only [hs.ne',↓reduceIte]
  exact hi.div_const _

theorem FlowData.size_nonuniform (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) :
    ∃ D : ℝ, ∀ t ∈ Icc 0 S,
      Integrable (sizePair s Φ t) (μ₀.prod μ₀) ∧ (∫ p,sizePair s Φ t p ∂μ₀.prod μ₀) ≤ D := by
  let _ := h.prob
  obtain ⟨B,hB,hf⟩ := h.force_each hs hd
  obtain ⟨E₀,hv⟩ := h.vmom
  refine ⟨B*E₀,?_⟩
  intro t ht
  have hx : Measurable (X Φ t) := (h.mp _ ht).measurable.fst
  have hu : Measurable (V Φ t) := (h.mp _ ht).measurable.snd
  have hk : Measurable (rieszForce (d:=d) s) := by unfold rieszForce;fun_prop
  have hm : Measurable (sizePair s Φ t) :=
    (hk.comp ((hx.comp measurable_fst).sub (hx.comp measurable_snd))).norm.mul
      (hu.comp measurable_fst).norm
  have hi := (hv t ht).2.1.const_mul B
  have hh (z : Z d) : Integrable (fun y => sizePair s Φ t (z,y)) μ₀ ∧
      (∫ y,sizePair s Φ t (z,y) ∂μ₀) ≤ B*‖V Φ t z‖ := by
    obtain ⟨hj,hj'⟩ := hf t ht z
    refine ⟨hj.norm.mul_const ‖V Φ t z‖,?_⟩
    simp only [sizePair,integral_mul_const]
    exact mul_le_mul_of_nonneg_right hj' (norm_nonneg _)
  obtain ⟨hi',hb⟩ := prod_dom hm.aestronglyMeasurable (fun p => by unfold sizePair;positivity)
    hi (ae_of_all _ hh)
  refine ⟨hi',hb.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hv t ht).2.2 hB

end KineticRiesz.Impl.LaneA.WeakEnvelope
