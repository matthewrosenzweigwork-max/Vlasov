module
public import KineticRiesz.Impl.LaneA.GlobalEnergy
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

/- Weighted-label version of the historical X7gRel and X7gFar escape estimate.
    Use the proved weighted dynamics, not a compact-data smooth-solution assumption. -/
theorem FlowData.ball_time (h : FlowData s c S μ₀ Φ M C) {a₁ Δ : ℝ} (hI : Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) S)
    (hstop : ∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1)
    {W : ℝ} (hW : 2 < W) {z z₀ : Phase d} (hzW : W ≤ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖) (r : ℝ) :
    volume {t ∈ Icc a₁ (a₁ + Δ) | ‖(Φ t z).1 - (Φ t z₀).1‖ < r} ≤
      ENNReal.ofReal (2 * r / (W - 2)) := by
  set u : Pos d := (Φ a₁ z).2 - (Φ a₁ z₀).2 with hu
  have hu0 : 0 < ‖u‖ := by linarith
  set e : Pos d := ‖u‖⁻¹ • u with he
  have he1 : ‖e‖ ≤ 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne']
  have heu : inner ℝ e u = ‖u‖ := by
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hder : ∀ w : Phase d, ∀ t ∈ Icc a₁ (a₁ + Δ),
      HasDerivWithinAt (fun τ => (Φ τ w).1) (Φ t w).2 (Icc a₁ (a₁ + Δ)) t := fun w t ht =>
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := Pos d) (F := Pos d)).comp_hasDerivWithinAt t
      ((h.ode w t (hI ht)).mono hI))
  refine volume_time_in_ball_le (by linarith) he1
    (fun t ht => (hder z t ht).sub (hder z₀ t ht)) (fun t ht => ?_)
  have hsplit : (Φ t z).2 - (Φ t z₀).2 = u + (((Φ t z).2 - (Φ a₁ z).2) - ((Φ t z₀).2 - (Φ a₁ z₀).2)) := by
    rw [hu]; abel
  rw [hsplit, inner_add_right, heu]
  have h2 : |inner ℝ e (((Φ t z).2 - (Φ a₁ z).2) - ((Φ t z₀).2 - (Φ a₁ z₀).2))| ≤ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h3 := norm_sub_le ((Φ t z).2 - (Φ a₁ z).2) ((Φ t z₀).2 - (Φ a₁ z₀).2)
    have h4 := hstop t ht z
    have h5 := hstop t ht z₀
    calc ‖e‖ * ‖((Φ t z).2 - (Φ a₁ z).2) - ((Φ t z₀).2 - (Φ a₁ z₀).2)‖ ≤ 1 * 2 :=
          mul_le_mul he1 (by linarith) (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have := neg_abs_le (inner ℝ e (((Φ t z).2 - (Φ a₁ z).2) - ((Φ t z₀).2 - (Φ a₁ z₀).2)))
  linarith

theorem FlowData.far_one (h : FlowData s c S μ₀ Φ M C) (hs0 : 0 < s) {a₁ Δ : ℝ} (hI : Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) S)
    (hstop : ∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1)
    {W : ℝ} (hW : 2 < W) {z z₀ : Phase d} (hzW : W ≤ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖) {R : ℝ} (hR : 0 < R) :
    ∫⁻ t in Icc a₁ (a₁ + Δ), (ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ)
        ((Φ t z).1 - (Φ t z₀).1) ≤
      ENNReal.ofReal (2 / (W - 2) * ((s + 1) / s) * R ^ (-s)) := by
  have hcont : ∀ w : Phase d, ContinuousOn (fun τ => (Φ τ w).1) (Icc a₁ (a₁ + Δ)) := fun w t ht =>
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := Pos d) (F := Pos d)).comp_hasDerivWithinAt t
      ((h.ode w t (hI ht)).mono hI)).continuousWithinAt
  have hYm : AEMeasurable (fun t => ‖(Φ t z).1 - (Φ t z₀).1‖) (volume.restrict (Icc a₁ (a₁ + Δ))) :=
    (((hcont z).sub (hcont z₀)).norm).aemeasurable measurableSet_Icc
  simp_rw [indicator_far_eq hR]
  refine lintegral_far_layer _ hYm hs0 hR (div_nonneg zero_le_two (by linarith))
    (fun r hr => ?_)
  rw [Measure.restrict_apply' measurableSet_Icc]
  refine (measure_mono fun t ht => ?_).trans
    ((h.ball_time hI hstop hW hzW r).trans_eq ?_)
  · exact ⟨ht.2, ht.1⟩
  · congr 1
    ring

end KineticRiesz.Impl.LaneA.WeakEnvelope
