module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneI.RU1b.MaximalFunction

set_option autoImplicit false

/-!
# X7g IC.6.5b: `Pos d` specialization of the RU-1b weak (1,1) bound

For `1 ≤ d`, `0 < α < ∞` and any `u : Pos d → ℝ≥0∞` (no hypothesis on `∫ u`), the centred maximal
function satisfies `volume {x | α < Mu x} ≤ 4^d α⁻¹ ∫ u`. The case `∫ u = ∞` is trivial.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHLS

open MeasureTheory
open scoped ENNReal

/-- IC.6.5b: weak (1,1) for the centred maximal function on `Pos d = EuclideanSpace ℝ (Fin d)` with `volume`.
Constant `4^d` depends on `d` only. No hypothesis on `∫ u` (the case `∫ u = ∞` is trivial). -/
theorem maxFn_weak_one_one_pos {d : ℕ} (hd : 1 ≤ d) (u : KineticRiesz.Pos d → ℝ≥0∞) {α : ℝ≥0∞}
    (hα : 0 < α) (hα' : α ≠ ∞) :
    volume {x : KineticRiesz.Pos d | α < KineticRiesz.Impl.LaneI.RU1b.maxFn volume u x}
      ≤ 4 ^ d * α⁻¹ * ∫⁻ y, u y ∂volume := by
  by_cases hI : ∫⁻ y, u y ∂volume = ∞
  · rw [hI, ENNReal.mul_top (by simp [hα'])]
    exact le_top
  · have hn : 0 < Module.finrank ℝ (KineticRiesz.Pos d) := by
      rw [finrank_euclideanSpace_fin]; omega
    have h := KineticRiesz.Impl.LaneI.RU1b.maxFn_weak_one_one (μ := volume) hn hI hα hα'
    rw [finrank_euclideanSpace_fin] at h
    exact h

end KineticRiesz.Impl.LaneI.X7gHLS
