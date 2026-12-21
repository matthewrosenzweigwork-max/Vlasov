module
public import KineticRiesz.Impl.LaneA.GlobalStop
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
theorem positive_data (he : EqRange d s) (hs : 0 < s)
    (hcase : (d=3 ∨ d=4) ∨ (2 ≤ d ∧ s = 0) ∨
      (5 ≤ d ∧ 0 < s ∧ s ≤ 3 * ((d:ℝ)-1) / ((d:ℝ)+2) ∧ (c < 0 → s < 2))) :
    3 ≤ d ∧ s ≤ 3 * ((d:ℝ)-1) / ((d:ℝ)+2) ∧ (c < 0 → s < 2) := by
  rcases hcase with h|h|h
  · rcases h with h|h <;> subst d <;> rcases he with he|he|he|he <;>
      norm_num at he <;> norm_num <;> constructor <;> intros <;> linarith
  · exact False.elim (hs.ne' h.2)
  exact ⟨by omega,h.2.2⟩

theorem global_lifespan : Consequences.GlobalLifespan := by
  intro d s hs0 c _ he hcase w f₀ hw hl
  rcases hs0.eq_or_lt with h|hs
  · subst s
    exact global_log (by rcases hcase with h|h|h <;> omega) he c hw hl
  obtain ⟨hd,hr,hneg⟩ := positive_data he hs hcase
  have hd' : 2 ≤ d := by omega
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨hreg,CK,hk⟩ := Consequences.scaled_force (d:=d) hs0 c
  exact global_of_velocity hd hs0 he hreg hk hw hl
    (fun T => positive_velocity hd' hs he c hneg hr hw hl T)

theorem global_consequences_of_main (hm : Consequences.Main233) :
    Consequences.cor_global_type := by
  intro d s hs0 c hc he hcase w f₀ hw hl
  exact Consequences.global_of_lifespan hm global_lifespan s hs0 c hc he hcase w f₀ hw hl

end KineticRiesz.Impl.LaneA.WeakEnvelope
