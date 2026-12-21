module
public import KineticRiesz.Impl.LaneA.GlobalCaps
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

variable {q : ℝ}

theorem power_cap [IsProbabilityMeasure μ₀] (e : Z d → E d) (hme : Measurable e)
    (hq : 0 < q) (hqd : q < (d:ℝ)) (hC : 0 ≤ C)
    (hρ : μ₀.map e ≤ ENNReal.ofReal C • volume) (x : E d) :
    Integrable (fun z => ‖x-e z‖ ^ (-q)) μ₀ ∧
      (∫ z, ‖x-e z‖ ^ (-q) ∂μ₀) ≤ 1 + C * ∫ y : E d, a q y := by
  have : IsProbabilityMeasure (μ₀.map e) := (Measure.isProbabilityMeasure_map_iff hme.aemeasurable).2 inferInstance
  have ha : Integrable (fun y => a q (x-y)) (ENNReal.ofReal C • volume) :=
    ((Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable
       (a_int hq hqd)).smul_measure ENNReal.ofReal_ne_top
  have hi := ha.mono_measure hρ
  have hmeas : Measurable (fun y => ‖x-y‖ ^ (-q)) :=
    (measurable_const.sub measurable_id).norm.pow_const _
  have h2 : Integrable (fun y => 1 + a q (x-y)) (μ₀.map e) := (integrable_const _).add hi
  have hb (y : E d) : ‖x-y‖ ^ (-q) ≤ 1 + a q (x-y) := by
    by_cases hh : x-y ∈ ball 0 1
    · unfold a;rw [indicator_of_mem hh];linarith
    · have h1 : 1 ≤ ‖x-y‖ := by simpa [mem_ball] using hh
      exact (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)).trans
        (le_add_of_nonneg_right (a_nonneg _ _))
  have h1 : Integrable (fun y => ‖x-y‖ ^ (-q)) (μ₀.map e) := by
    apply h2.mono' hmeas.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb y
  refine ⟨h1.comp_measurable hme,?_⟩
  rw [← integral_map hme.aemeasurable hmeas.aestronglyMeasurable]
  apply (integral_mono h1 h2 hb).trans
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  apply add_le_add_right
  apply (integral_mono_measure hρ (ae_of_all _ fun y => a_nonneg _ _) ha).trans
  rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul,integral_sub_left_eq_self]

theorem FlowData.coarse (h : FlowData s c S μ₀ Φ M C) :
    ∃ R : ℝ,1 ≤ R ∧ ∀ t ∈ Icc 0 S, (∀ z,‖V Φ t z-z.2‖ ≤ R-1) ∧
      μ₀.map (X Φ t) ≤ ENNReal.ofReal (C*R^d) • volume := by
  obtain ⟨G,hG,hl⟩ := h.vlip
  have hr : 1 ≤ 1+G*|S| := le_add_of_nonneg_right (by positivity)
  refine ⟨_,hr,?_⟩
  intro t ht
  have hb : ∀ z, ‖V Φ t z-z.2‖ ≤ 1+G*|S|-1 := by
    intro z
    have hx := hl z t ht 0 (left_mem_Icc.mpr (ht.1.trans ht.2))
    rw [show V Φ 0 z = z.2 from by simp [V,h.init],sub_zero,abs_of_nonneg ht.1] at hx
    rw [add_sub_cancel_left]
    exact hx.trans (mul_le_mul_of_nonneg_left (ht.2.trans (le_abs_self _)) hG)
  exact ⟨hb,h.space t ht _ hr hb⟩

theorem FlowData.powers (h : FlowData s c S μ₀ Φ M C) (hq : 0 < q) (hqd : q < (d:ℝ)) :
    ∃ B : ℝ,0 ≤ B ∧ ∀ t ∈ Icc 0 S, ∀ x : E d,
      Integrable (fun z => ‖x-X Φ t z‖ ^ (-q)) μ₀ ∧
      (∫ z, ‖x-X Φ t z‖ ^ (-q) ∂μ₀) ≤ B := by
  let _ := h.prob
  obtain ⟨R,hR,hcap⟩ := h.coarse
  have hp : 0 ≤ C*R^d := mul_nonneg (zero_le_one.trans h.cc) (pow_nonneg (zero_le_one.trans hR) _)
  refine ⟨_,add_nonneg zero_le_one (mul_nonneg hp (integral_nonneg (μ:=volume) (fun y : E d => a_nonneg q y))),?_⟩
  intro t ht
  exact power_cap _ (h.mp _ ht).measurable.fst hq hqd hp (hcap t ht).2

end KineticRiesz.Impl.LaneA.WeakEnvelope
