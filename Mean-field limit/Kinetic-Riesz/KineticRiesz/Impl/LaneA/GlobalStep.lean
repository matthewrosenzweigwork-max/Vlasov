module
public import KineticRiesz.Impl.LaneA.GlobalSum
public import KineticRiesz.Impl.LaneA.GlobalVelocity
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
theorem step_constant (s c : ℝ) (μ₀ : Measure (Z d)) (M C : ℝ)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (hneg : c < 0 → s < 2)
    (hr : s ≤ 3 * ((d:ℝ)-1) / ((d:ℝ)+2)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ S Φ, FlowData s c S μ₀ Φ M C →
    ∀ u Δ A : ℝ, 0 ≤ Δ → 2 ≤ A → Icc u (u+Δ) ⊆ Icc 0 S →
      (∀ t ∈ Icc u (u+Δ), ∀ z, ‖V Φ t z - V Φ u z‖ ≤ 1) →
      (∀ z, ‖V Φ u z-z.2‖ ≤ A-2) →
      ∀ z₀, ‖V Φ (u+Δ) z₀ - V Φ u z₀‖ ≤ C₁ * (Δ + Δ ^ (s/((d:ℝ)-1)) * A ^ (s/((d:ℝ)-1))) := by
  let σ := s / ((d:ℝ)-1)
  have hd' : 0 < (d:ℝ)-1 := by linarith
  have hσ : 0 < σ := div_pos hs hd'
  have hσ' : σ < 1 := (div_lt_one hd').mpr (by linarith)
  have he : ((d:ℝ)+3) * σ - 3 ≤ σ := by
    have hf : ((d:ℝ)+2) * σ ≤ 3 := by
      rw [show σ = s / ((d:ℝ)-1) from rfl,← mul_div_assoc, div_le_iff₀ hd']
      linarith [(le_div_iff₀ (by linarith : 0 < (d:ℝ)+2)).mp hr]
    linarith
  obtain ⟨J,hJ,hj⟩ := globalP_dyadic_sum (d:=d) hσ hσ' he
  obtain ⟨D,_,hekin⟩ := flow_kinetic s c μ₀ M C hs hd hneg
  refine ⟨|stepCoef d s c M C D J|,abs_nonneg _,?_⟩
  intro S Φ h u Δ A hΔ hA hI hstop ha z₀
  have ha' : 0 < A := by linarith
  rcases hΔ.eq_or_lt with h₀ | ht
  · subst Δ
    rw [add_zero,sub_self,norm_zero]
    positivity
  have hb := h.sweep_sum hs hd hI ht hA (hekin _ _ h _ (hI (left_mem_Icc.mpr (by linarith))))
    hstop ha z₀ rfl (hj Δ A ht.le (by linarith))
  have hv := (h.velocity_sweep hs hd hI ht.le z₀).trans (mul_le_mul' le_rfl hb)
  have hp := coef_pos d s M C h.cc
  have hl : 0 ≤ lowCoef d s M C := by unfold lowCoef; positivity
  have hh : 0 ≤ highCoef d s M C D := by unfold highCoef; positivity
  rw [← ENNReal.ofReal_mul (abs_nonneg _)] at hv
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self (stepCoef d s c M C D J)) (by positivity))
  apply ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv).trans
  unfold stepCoef
  rw [mul_assoc |c|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hq : 0 ≤ Δ ^ (s / ((d:ℝ)-1)) * A ^ (s / ((d:ℝ)-1)) := by positivity
  linarith [mul_nonneg hl hq, mul_nonneg (mul_nonneg hh hJ) ht.le]

end KineticRiesz.Impl.LaneA.WeakEnvelope
