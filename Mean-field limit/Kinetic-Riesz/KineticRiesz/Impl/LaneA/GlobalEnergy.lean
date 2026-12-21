module
public import KineticRiesz.Impl.LaneA.GlobalKin
public import KineticRiesz.Impl.LaneA.GlobalPairFTC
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

def doubleEnergy (s c : ℝ) (μ₀ : Measure (Z d)) : ℝ :=
  (∫ z, ‖z.2‖ ^ 2 ∂μ₀) + c/s * ∫ p, ‖p.1.1-p.2.1‖ ^ (-s) ∂μ₀.prod μ₀

theorem FlowData.push (h : FlowData s c S μ₀ Φ M C) (ht : T ∈ Icc 0 S) :
    IsProbabilityMeasure (μ₀.map (Φ T)) ∧ μ₀.map (Φ T) ≤ ENNReal.ofReal M • volume ∧
    Integrable (fun z => ‖z.2‖ ^ 2) (μ₀.map (Φ T)) := by
  let _ := h.prob
  have hp := h.mp _ ht
  have hh := hp.measurable
  obtain ⟨_,hv⟩ := h.vmom
  refine ⟨(Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance,?_,?_⟩
  · apply (Measure.map_mono h.bound hh).trans
    rw [Measure.map_smul _ hh.aemeasurable, hp.map_eq]
  · exact (integrable_map_measure (measurable_snd.norm.pow_const (2:ℕ)).aestronglyMeasurable
      hh.aemeasurable).2 (hv T ht).1

theorem FlowData.lag_energy (h : FlowData s c S μ₀ Φ M C) (hs : 0 < s)
    (ht : T ∈ Icc 0 S) : doubleEnergy s c (μ₀.map (Φ T)) =
      (∫ z, ‖V Φ T z‖ ^ 2 ∂μ₀) + c * ∫ p,pot s Φ T p ∂μ₀.prod μ₀ := by
  let _ := h.prob
  have hp := (h.mp _ ht).measurable
  have hm : Measurable (fun p : PZ d => ‖p.1.1-p.2.1‖ ^ (-s)) :=
    (measurable_fst.fst.sub measurable_snd.fst).norm.pow_const _
  unfold doubleEnergy
  rw [Measure.map_prod_map _ _ hp hp, integral_map hp.aemeasurable
    (measurable_snd.norm.pow_const (2:ℕ)).aestronglyMeasurable,
    integral_map (hp.prodMap hp).aemeasurable hm.aestronglyMeasurable]
  congr 1
  simp only [pot,rieszPotential,hs.ne',↓reduceIte,integral_div]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  rfl

theorem FlowData.energy (h : FlowData s c S μ₀ Φ M C) (hs : 0 < s) (hd : s+1 < (d:ℝ))
    (ht : T ∈ Icc 0 S) : doubleEnergy s c (μ₀.map (Φ T)) = doubleEnergy s c μ₀ := by
  have h₀ := h.lag_energy hs (left_mem_Icc.mpr (ht.1.trans ht.2))
  rw [show Φ 0 = id from funext h.init,Measure.map_id] at h₀
  rw [h.lag_energy hs ht, h₀]
  simp only [V,h.init]
  have h₁ := h.kinetic_change hs hd ht
  have h₂ := h.potential_change hs hd ht
  unfold V at h₁
  linarith [congrArg (fun x : ℝ => c*x) h₂]

theorem flow_kinetic (s c : ℝ) (μ₀ : Measure (Z d)) (M C : ℝ)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (hneg : c < 0 → s < 2) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (S : ℝ) (Φ : ℝ → Z d → Z d), FlowData s c S μ₀ Φ M C →
      ∀ t ∈ Icc 0 S, (∫ z, ‖V Φ t z‖^2 ∂μ₀) ≤ D := by
  have hf : ∃ D : ℝ, ∀ (ν : Measure (Z d)) [IsProbabilityMeasure ν],
      ν ≤ ENNReal.ofReal M • volume → Integrable (fun z => ‖z.2‖ ^ 2) ν →
      doubleEnergy s c ν = doubleEnergy s c μ₀ → (∫ z, ‖z.2‖ ^ 2 ∂ν) ≤ D := by
    by_cases hc : c < 0
    · obtain ⟨D,hD⟩ := kinetic_uniform hs (by linarith : s < (d:ℝ)) (hneg hc)
        (ENNReal.ofReal_ne_top (r:=M)) (doubleEnergy s c μ₀ / 2) c
      exact ⟨D, fun ν _ hn hi he => hD ν hn hi (div_le_div_of_nonneg_right he.le (by norm_num))⟩
    · refine ⟨doubleEnergy s c μ₀,?_⟩
      intro ν _ _ _ he
      rw [← he, doubleEnergy]
      exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (le_of_not_gt hc) hs.le)
        (integral_nonneg fun _ => by positivity))
  obtain ⟨D,hD⟩ := hf
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro S Φ h t ht
  obtain ⟨hp,hm,hi⟩ := h.push ht
  have hh := hD _ hm hi (h.energy hs hd ht)
  rw [integral_map (h.mp _ ht).measurable.aemeasurable
    (measurable_snd.norm.pow_const (2:ℕ)).aestronglyMeasurable] at hh
  exact hh.trans (le_max_right _ _)

end KineticRiesz.Impl.LaneA.WeakEnvelope
