module

public import KineticRiesz.Frozen.LaneH.IsProbDens
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set KineticRiesz KineticRiesz.LaneH
open scoped ContDiff

variable {d : ℕ}

def radialBump (x : Pos d) : ℝ :=
  expNegInvGlue (1 - ‖x‖ ^ 2)

theorem radialBump_smooth : ContDiff ℝ ∞ (radialBump (d := d)) := by
  have h : ContDiff ℝ ∞ (fun x : Pos d => 1 - ‖x‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  exact expNegInvGlue.contDiff.comp h

theorem radialBump_pos {x : Pos d} (hx : ‖x‖ < 1) : 0 < radialBump x := by
  exact expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg x])

theorem radialBump_zero {x : Pos d} (hx : 1 ≤ ‖x‖) : radialBump x = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith)

theorem radialBump_compact : HasCompactSupport (radialBump (d := d)) := by
  exact (isCompact_closedBall (0 : Pos d) 1).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => by
      by_contra hn
      exact hx (radialBump_zero (not_le.mp (mem_closedBall_zero_iff.not.1 hn)).le))
      Metric.isClosed_closedBall)

def compactRadial (d : ℕ) (x : Pos d) : ℝ :=
  radialBump x / ∫ y : Pos d, radialBump y

theorem compactRadial_properties :
    IsProbDens (compactRadial d) ∧
    (∀ x y : Pos d, ‖x‖ = ‖y‖ → compactRadial d x = compactRadial d y) ∧
    ContDiff ℝ ∞ (compactRadial d) ∧
    (∀ x : Pos d, ‖x‖ < 1 → 0 < compactRadial d x) ∧
    (∀ x : Pos d, 1 ≤ ‖x‖ → compactRadial d x = 0) := by
  have hi : Integrable (radialBump (d := d)) :=
    radialBump_smooth.continuous.integrable_of_hasCompactSupport radialBump_compact
  have hpos : 0 < ∫ y : Pos d, radialBump y :=
    radialBump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      radialBump_compact (fun _ => expNegInvGlue.nonneg _) (radialBump_pos (x := 0) (by simp)).ne'
  refine ⟨⟨fun _ => div_nonneg (expNegInvGlue.nonneg _) hpos.le, hi.div_const _,?_⟩,
    ?_,radialBump_smooth.div_const _,fun x hx => div_pos (radialBump_pos hx) hpos,?_⟩
  · change (∫ x : Pos d, radialBump x / (∫ y : Pos d, radialBump y)) = 1
    rw [integral_div,div_self hpos.ne']
  · intro x y h
    simp only [compactRadial,radialBump,h]
  · intro x hx
    simp only [compactRadial,radialBump_zero hx,zero_div]

end KineticRiesz.Impl.LaneH.SlowUltra
