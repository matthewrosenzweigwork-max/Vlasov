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

abbrev PZ (d : ℕ) := Z d × Z d

def sep (Φ : ℝ → Z d → Z d) (t : ℝ) (p : PZ d) : E d :=
  X Φ t p.1-X Φ t p.2

def sizePair (s : ℝ) (Φ : ℝ → Z d → Z d) (t : ℝ) (p : PZ d) : ℝ :=
  ‖rieszForce s (sep Φ t p)‖ * ‖V Φ t p.1‖

def work (s : ℝ) (Φ : ℝ → Z d → Z d) (t : ℝ) (p : PZ d) : ℝ :=
  inner ℝ (V Φ t p.1) (rieszForce s (sep Φ t p))

def pot (s : ℝ) (Φ : ℝ → Z d → Z d) (t : ℝ) (p : PZ d) : ℝ :=
  rieszPotential s (sep Φ t p)

theorem work_le (s : ℝ) (Φ : ℝ → Z d → Z d) (t : ℝ) (p : PZ d) :
    ‖work s Φ t p‖ ≤ sizePair s Φ t p := by
  rw [work, sizePair,Real.norm_eq_abs,mul_comm]
  exact abs_real_inner_le_norm _ _

theorem FlowData.motion (h : FlowData s c S μ₀ Φ M C) (z : Z d) :
    ContinuousOn (fun u => Φ u z) (Icc 0 S) :=
  fun t ht => (h.ode z t ht).continuousWithinAt

theorem FlowData.vmom (h : FlowData s c S μ₀ Φ M C) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 S,
      Integrable (fun z => ‖V Φ t z‖ ^ 2) μ₀ ∧
      Integrable (fun z => ‖V Φ t z‖) μ₀ ∧ (∫ z, ‖V Φ t z‖ ∂μ₀) ≤ B := by
  let _ := h.prob
  obtain ⟨R,hR,hb⟩ := h.coarse
  let b (z : Z d) := 1 + 2 * ‖z.2‖^2 + 2 * R^2
  have hbi : Integrable b μ₀ := ((integrable_const _).add (h.second.const_mul _)).add (integrable_const _)
  refine ⟨∫ z,b z ∂μ₀,?_⟩
  intro t ht
  have hv : Measurable (V Φ t) := (h.mp _ ht).measurable.snd
  have hq (z) : ‖V Φ t z‖^2 ≤ b z - 1 := by
    have hh := (norm_le_norm_sub_add (V Φ t z) z.2).trans
      (add_le_add_left ((hb t ht).1 z) _)
    unfold b
    nlinarith [sq_nonneg (R-‖z.2‖),norm_nonneg (V Φ t z)]
  have hn (z) : ‖V Φ t z‖ ≤ b z := by nlinarith [hq z,sq_nonneg (‖V Φ t z‖ - 1)]
  have hi : Integrable (fun z => ‖V Φ t z‖) μ₀ := by
    apply hbi.mono' hv.norm.aestronglyMeasurable
    exact ae_of_all _ fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hn _
  refine ⟨hbi.mono' (hv.norm.pow_const (2:ℕ)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_),hi,integral_mono hi hbi hn⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  linarith [hq z]

theorem FlowData.force_each (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 S, ∀ z,
      Integrable (fun y => rieszForce s (sep Φ t (z,y))) μ₀ ∧
      (∫ y, ‖rieszForce s (sep Φ t (z,y))‖ ∂μ₀) ≤ B := by
  obtain ⟨B,hB,hb⟩ := h.powers (by linarith : 0 < s+1) hd
  refine ⟨B,hB,?_⟩
  intro t ht z
  have hx : Measurable (X Φ t) := (h.mp _ ht).measurable.fst
  obtain ⟨hi,hle⟩ := hb t ht (X Φ t z)
  refine ⟨hi.mono' ?_ (ae_of_all _ fun y => (exact_force_norm hs _).le),?_⟩
  · unfold sep rieszForce
    exact Measurable.aestronglyMeasurable (by dsimp; fun_prop)
  · simp_rw [exact_force_norm hs]; exact hle

end KineticRiesz.Impl.LaneA.WeakEnvelope
