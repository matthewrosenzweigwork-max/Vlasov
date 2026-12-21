module

public import KineticRiesz.Impl.LaneO.Packet.DetSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Lane O checked helper: lem:packet S-E3 node `det_derivs_bounded`
Author: worker-O (Claude Sonnet 5.5), 2026-12-16. On a ball `‖M‖ ≤ B'` of the finite-dimensional space of endomorphisms of
`Pos d = EuclideanSpace ℝ (Fin d)`, every iterated derivative of `det` of order `≤ n` is bounded (continuity of `D^i det` on a compact ball;
`det` is `C^∞`, `DetSmooth.contDiff_det_euclid`). Used as the constant `C` of the Faà di Bruno bound for `det ∘ M` in S-E3. Mathlib only. No frozen statement. -/

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneO.Packet

open Metric

/-- All iterated derivatives of `det`, of orders `≤ n`, are bounded on each norm ball. -/
theorem det_derivs_bounded (d n : ℕ) (B : ℝ) :
    ∃ C : ℝ, ∀ i : ℕ, i ≤ n → ∀ M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d), ‖M‖ ≤ B →
      ‖iteratedFDeriv ℝ i (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => f.det) M‖ ≤ C := by
  have hcd := contDiff_det_euclid d
  have hone : ∀ i : ℕ, ∃ C : ℝ, ∀ M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d), ‖M‖ ≤ B →
      ‖iteratedFDeriv ℝ i (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => f.det) M‖ ≤ C := by
    intro i
    have hc : Continuous fun M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ i (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) => f.det) M :=
      hcd.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) B).exists_bound_of_continuousOn
      hc.continuousOn
    exact ⟨C, fun M hM => hC M (by simpa using hM)⟩
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := hone 0
    refine ⟨C, fun i hi M hM => ?_⟩
    obtain rfl : i = 0 := by omega
    exact hC M hM
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := hone (n + 1)
    refine ⟨max C C', fun i hi M hM => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · exact (hC i (by omega) M hM).trans (le_max_left _ _)
    · obtain rfl : i = n + 1 := by omega
      exact (hC' M hM).trans (le_max_right _ _)
end KineticRiesz.Impl.LaneO.Packet
end
