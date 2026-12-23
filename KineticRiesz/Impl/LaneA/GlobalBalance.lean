module
public import KineticRiesz.Impl.LaneA.GlobalFar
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
def highCoef (d : ℕ) (s M C D : ℝ) : ℝ :=
  2 * (ballCoef d s M C + 4 * |D| * ((s+1)/s))

theorem FlowData.sweep_high (h : FlowData s c S μ₀ Φ M C)
    (hs : 0 < s) (hd : s+1 < (d:ℝ)) (hI : Icc u (u+Δ) ⊆ Icc 0 S)
    (hΔ : 0 < Δ) (hA : 2 ≤ A) (hW : 4 ≤ W) (hD : (∫ z, ‖V Φ u z‖ ^ 2 ∂μ₀) ≤ D)
    (hstop : ∀ t ∈ Icc u (u+Δ), ∀ z, ‖V Φ t z - V Φ u z‖ ≤ 1)
    (ha : ∀ z, ‖V Φ u z-z.2‖ ≤ A-2) (hm : MeasurableSet G₀)
    (hg : ∀ z ∈ G₀,W ≤ min ‖V Φ u z‖ ‖V Φ u z - V Φ u z₀‖)
    (hg' : ∀ z ∈ G₀,min ‖V Φ u z‖ ‖V Φ u z - V Φ u z₀‖ < 2*W) :
    (∫⁻ z in G₀,sweep s Φ u Δ z₀ z ∂μ₀) ≤
      ENNReal.ofReal (highCoef d s M C D * (Δ * min W A ^ d) ^ (s / ((d:ℝ)-1)) *
        W ^ (-3 + 3 * (s / ((d:ℝ)-1)))) := by
  have hd' : 2 ≤ d := by
    have : (1:ℝ) < d := by linarith
    have h1 : 1 < d := by exact_mod_cast this
    exact h1
  have hw : 0 < W := by linarith
  have he : 0 < min W A := lt_min hw (by linarith)
  have hx : 0 < Δ * min W A ^ d := by positivity
  have hp := coef_pos d s M C h.cc
  let R := ((Δ * min W A ^ d) * W ^ (3:ℝ)) ^ (-1 / ((d:ℝ)-1))
  have hR : 0 < R := by unfold R; positivity
  have hn := h.sweep_near hs hd hI hΔ.le (by linarith : 1 ≤ W) hA hstop ha hg' hR z₀
  have hf := h.sweep_far hs hI hΔ.le hW hR hD hstop hm hg
  rw [h.sweep_split hI R]
  apply (add_le_add hn hf).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (balance_real hd' hx hw hp (by positivity))

end KineticRiesz.Impl.LaneA.WeakEnvelope
