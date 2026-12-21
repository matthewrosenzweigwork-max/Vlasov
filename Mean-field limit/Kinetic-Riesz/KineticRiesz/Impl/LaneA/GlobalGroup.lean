module
public import KineticRiesz.Impl.LaneA.GlobalRays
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

def capD (d : ℕ) (M C : ℝ) : ℝ :=
  max C (M * (2 * (3:ℝ)^d * (volume (ball (0 : Pos d) 1)).toReal))

theorem FlowData.group_ball (h : FlowData s c S μ₀ Φ M C)
    (ht : t ∈ Icc 0 S) (hW : 1 ≤ W)
    (hstop : ∀ z, ‖V Φ t z - V Φ u z‖ ≤ 1)
    (hg : ∀ z ∈ G₀,min ‖V Φ u z‖ ‖V Φ u z - v‖ < 2*W) :
    (μ₀.restrict G₀).map (X Φ t) ≤ ENNReal.ofReal (capD d M C * W^d) • volume := by
  have hv : Measurable (X Φ t) := (h.mp _ ht).measurable.fst
  let U := closedBall (0 : E d) (3*W) ∪ closedBall v (3*W)
  have hU : MeasurableSet U := measurableSet_closedBall.union measurableSet_closedBall
  have hball (z) (hz : z ∈ G₀) : V Φ t z ∈ U := by
    have h4 (a : E d) : ‖V Φ t z-a‖ ≤ 1 + ‖V Φ u z-a‖ := by
      have := norm_add_le (V Φ t z - V Φ u z) (V Φ u z - a)
      rw [sub_add_sub_cancel] at this
      linarith [hstop z]
    rcases min_lt_iff.mp (hg _ hz) with h₁ | h₂
    · left
      rw [mem_closedBall_zero_iff]
      have := h4 0
      simp only [sub_zero] at this
      linarith
    · right
      rw [mem_closedBall,dist_eq_norm]
      linarith [h4 v]
  have hW' : 0 ≤ W := by linarith
  have hM := h.cm
  have hvol : ENNReal.ofReal M * volume U ≤ ENNReal.ofReal (capD d M C * W ^ d) := by
    apply (mul_le_mul' le_rfl (measure_union_le _ _)).trans
    rw [Measure.addHaar_closedBall _ _ (by positivity), Measure.addHaar_closedBall _ _ (by positivity),
      finrank_euclideanSpace_fin]
    apply le_trans _ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_right C _) (pow_nonneg hW' d)))
    rw [mul_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ M * (2 * (3:ℝ)^d * (volume (ball (0 : Pos d) 1)).toReal)), ENNReal.ofReal_mul hM,ENNReal.ofReal_mul (by positivity : 0 ≤ (3:ℝ)^d),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (3:ℝ)^d), ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    exact le_of_eq (by ring)
  apply Measure.le_iff.mpr
  intro E₀ hE
  rw [Measure.map_apply hv hE,Measure.restrict_apply (hv hE),Measure.smul_apply,smul_eq_mul]
  have hsub : X Φ t ⁻¹' E₀ ∩ G₀ ⊆ Φ t ⁻¹' (E₀ ×ˢ U) :=
    fun z hz => ⟨hz.1,hball _ hz.2⟩
  apply (measure_mono hsub).trans
  rw [← Measure.map_apply (h.mp _ ht).measurable (hE.prod hU)]
  apply ((h.push ht).2.1 (E₀ ×ˢ U)).trans
  rw [Measure.smul_apply,smul_eq_mul,Measure.volume_eq_prod,Measure.prod_prod,
    mul_comm (volume E₀),←mul_assoc]
  exact mul_le_mul' hvol le_rfl

theorem FlowData.group_cap (h : FlowData s c S μ₀ Φ M C)
    (ht : t ∈ Icc 0 S) (hW : 1 ≤ W) (hA : 2 ≤ A)
    (hstop : ∀ z, ‖V Φ t z - V Φ u z‖ ≤ 1)
    (ha : ∀ z, ‖V Φ u z-z.2‖ ≤ A-2)
    (hg : ∀ z ∈ G₀,min ‖V Φ u z‖ ‖V Φ u z - v‖ < 2*W) :
    (μ₀.restrict G₀).map (X Φ t) ≤ ENNReal.ofReal (capD d M C * min W A ^ d) • volume := by
  rcases le_total W A with hwa|hwa
  · rw [min_eq_left hwa];exact h.group_ball ht hW hstop hg
  rw [min_eq_right hwa]
  apply (Measure.map_mono Measure.restrict_le_self (show Measurable (X Φ t) from
    (h.mp _ ht).measurable.fst)).trans
  apply (h.space _ ht _ (by linarith : 1 ≤ A) (fun z => by
    have := norm_add_le (V Φ t z-V Φ u z) (V Φ u z-z.2)
    rw [sub_add_sub_cancel] at this
    linarith [hstop z,ha z])).trans
  apply Measure.le_iff.mpr
  intro E₀ _
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _))) le_rfl

end KineticRiesz.Impl.LaneA.WeakEnvelope
