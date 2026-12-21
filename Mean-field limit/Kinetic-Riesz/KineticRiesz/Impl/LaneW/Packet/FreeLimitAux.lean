module

public import KineticRiesz.Impl.LaneH.Packet.Law
public import KineticRiesz.Frozen.Shared.densMeas

/-! # Lane W (Claude Sonnet 5.5): lem:packet P29, shared a.e. support bounds for `densMeas f₀`
Author: lane W, 2026-12-16.  Reviewer: Q.  `densMeas f₀` is carried by `tsupport f₀` (`Packet.Law.densMeas_compl_tsupport`, lane H); for a compactly supported datum
the positions and velocities are therefore `densMeas f₀`-a.e. bounded.  Used by S-L1, S-L2, S-L3.  No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneW.Packet

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.Impl.LaneH.Packet

variable {d : ℕ}

/-- `densMeas f₀`-almost every point lies in `tsupport f₀`. -/
theorem ae_mem_tsupport (f₀ : Phase d → ℝ) : ∀ᵐ z ∂(densMeas f₀), z ∈ tsupport f₀ := by
  rw [ae_iff]
  exact densMeas_compl_tsupport f₀

/-- `densMeas f₀`-a.e. the phase point is bounded (the datum has compact support). -/
theorem ae_norm_bound {f₀ : Phase d → ℝ} (hc : HasCompactSupport f₀) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ z ∂(densMeas f₀), ‖z‖ ≤ R := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Phase d)
  refine ⟨|R|, abs_nonneg R, (ae_mem_tsupport f₀).mono (fun z hz => ?_)⟩
  have h1 : ‖z‖ ≤ R := by simpa using hR hz
  exact h1.trans (le_abs_self R)

/-- `densMeas f₀`-a.e. the velocity is bounded (the datum has compact support). -/
theorem ae_snd_bound {f₀ : Phase d → ℝ} (hc : HasCompactSupport f₀) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ z ∂(densMeas f₀), ‖z.2‖ ≤ R := by
  obtain ⟨R, hR0, hR⟩ := ae_norm_bound hc
  exact ⟨R, hR0, hR.mono (fun z hz => (norm_snd_le z).trans hz)⟩

end KineticRiesz.Impl.LaneW.Packet

end
