module

public import KineticRiesz.Impl.LaneD.SpatialDecay
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

set_option autoImplicit false
public section
noncomputable section
open MeasureTheory KineticRiesz
open scoped SchwartzMap

namespace KineticRiesz.Impl.LaneH.GibbsUltra

open KineticRiesz.Impl.LaneD.SpatialDecay

/-- A Schwartz datum has bounded spatial density, without imposing any support radius. -/
theorem spatialDensity_bounded_of_schwartz {d : ℕ} (F : SchwartzMap (Phase d) ℝ) :
    ∃ C : ℝ, ∀ x, spatialDensity (⇑F) x ≤ C := by
  have h : PhaseDecay 0 (fun _ : Unit => ⇑F) :=
    by
      simpa only [Nat.cast_zero] using (phaseDecay_of_decay
        (φ := fun _ : Unit => ⇑F) (fun _ => F.smooth')
        (fun k N => ⟨SchwartzMap.seminorm ℝ N k F, fun _ z => SchwartzMap.le_seminorm ℝ N k F z⟩) 0)
  obtain ⟨K, hK⟩ := h.bound
  refine ⟨K * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))), fun x => ?_⟩
  have h0 := KineticRiesz.Impl.LaneD.SpatialDecay.norm_vint_le (hK ()) x
  have h1 : ‖spatialDensity (⇑F) x‖ ≤ K * (∫ v : Pos d, (1 + ‖v‖) ^ (-((d : ℝ) + 1))) := by
    simpa only [KineticRiesz.Impl.LaneD.SpatialDecay.spatialDensity_eq_vint, neg_zero,
      Real.rpow_zero, mul_one] using h0
  exact (le_abs_self _).trans h1

end KineticRiesz.Impl.LaneH.GibbsUltra
