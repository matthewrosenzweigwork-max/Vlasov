module

public import KineticRiesz.Impl.LaneW.Packet.FreeLimitAux
public import KineticRiesz.Impl.LaneH.Packet.MomentId
import all KineticRiesz.Impl.LaneH.Packet.MomentId
public import KineticRiesz.Impl.LaneH.G4b.Comp

/-! # Lane W (Claude Sonnet 5.5): lem:packet P29, S-L3 `meas_in_time`
Author: lane W, 2026-12-16.  Reviewer: Q.  Statement text: `notes/SL1..SL3` (H fit check FIT, SL_FIT_CHECK c4a3f9b4).
For a smooth solution `f` of coupling `κ ≠ 0` on `[0,T]` with compact-support datum, the time integrand
`t ↦ ∫ B(v, F_t(x)) d(densMeas (f t))` is continuous on `[0,T]`: by P25 (b) (`moment_slice`) it equals `(2κ)⁻¹ ∫ momU t z d(densMeas f₀)`, a parameter integral of a
jointly continuous bounded integrand (`momU_cont_tau`, `momU_bound`) over the finite measure `densMeas f₀` (`continuous_of_dominated`).  Hence it is continuous on `Ioi 0`
and `AEStronglyMeasurable` there.
* `continuousOn_J`: continuity on `[0,T]`;
* `meas_in_time`: S-L3 (discharges `hmeas` of `freeLimit_of_uniform`).
Reuse (provenance): `LaneW.Packet.FreeLimitAux.ae_snd_bound` (own), `Packet.MomentId` (`momU`, `momU_cont_tau`, `momU_meas_z`, `momU_bound`, `moment_slice`, `densMeas_init_finite`; lane H, R401),
`G4b.exists_smoothCharFlow`.  No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneW.Packet

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.Impl.LaneH.Packet

variable {d : ℕ}

/-- the time integrand of P29 is continuous on `[0,T]` for a smooth solution of coupling `κ ≠ 0`. -/
theorem continuousOn_J {s κ T : ℝ} (hd : 2 ≤ d) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hT : 0 < T)
    (hκ : κ ≠ 0) {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s κ f₀ 0 T f)
    (hc : HasCompactSupport f₀) :
    ContinuousOn (fun t : ℝ => ∫ z, packetB hd z.2 (rieszFieldSmooth s (f t) z.1) ∂(densMeas (f t)))
      (Icc (0 : ℝ) T) := by
  obtain ⟨Φ, hΦ⟩ := KineticRiesz.Impl.LaneH.G4b.exists_smoothCharFlow hs hf le_rfl hT.le
  have : IsFiniteMeasure (densMeas f₀) := densMeas_init_finite hT hf hc
  obtain ⟨R, -, hR⟩ := ae_snd_bound hc
  obtain ⟨C, hC⟩ := momU_bound hd hs hT hf hΦ R
  have hK : Continuous (fun τ : ℝ => ∫ z, momU hd s κ T hT f Φ τ z ∂(densMeas f₀)) := by
    refine continuous_of_dominated (bound := fun _ => C)
      (fun τ => (momU_meas_z hd hs hT hf hΦ τ).aestronglyMeasurable) (fun τ => ?_) (integrable_const C)
      (Filter.Eventually.of_forall fun z => momU_cont_tau hd hs hT hf hΦ z)
    filter_upwards [hR] with z hz
    rw [Real.norm_eq_abs]
    exact hC z hz τ
  have hform : ∀ τ ∈ Icc (0 : ℝ) T,
      ∫ z, packetB hd z.2 (rieszFieldSmooth s (f τ) z.1) ∂(densMeas (f τ)) =
        (2 * κ)⁻¹ * ∫ z, momU hd s κ T hT f Φ τ z ∂(densMeas f₀) := by
    intro τ hτ
    have hm : ∀ z, momU hd s κ T hT f Φ τ z =
        2 * κ * packetB hd (Φ τ z).2 (rieszFieldSmooth s (f τ) (Φ τ z).1) := fun z => by
      simp [momU, projIcc_of_mem hT.le hτ]
    simp only [hm]
    rw [integral_const_mul, moment_slice hd hs hT hf hΦ hτ]
    have h2 : (2 * κ) ≠ 0 := mul_ne_zero two_ne_zero hκ
    field_simp
  exact ((continuous_const.mul hK).continuousOn).congr hform

/-- **S-L3** (`meas_in_time`). For each `κ ∈ (0, κ₀)` the P29 time integrand is `AEStronglyMeasurable` on `Ioi 0`. -/
theorem meas_in_time (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < d)
    {f₀ : Phase d → ℝ} (hc : HasCompactSupport f₀) {κ0 : ℝ} (fam : ℝ → ℝ → Phase d → ℝ)
    (hsol : ∀ κ ∈ Ioo 0 κ0, ∀ T : ℝ, 0 < T → IsSmoothRieszSol s κ f₀ 0 T (fam κ)) :
    ∀ κ ∈ Ioo 0 κ0, AEStronglyMeasurable
      (fun t : ℝ => ∫ z, packetB hd z.2 (rieszFieldSmooth s (fam κ t) z.1) ∂(densMeas (fam κ t)))
      (volume.restrict (Ioi (0 : ℝ))) := by
  intro κ hκ
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  have hT : (0 : ℝ) < t + 1 := by linarith
  have hcon := continuousOn_J hd (Or.inl ⟨hs0, hsd⟩) hT hκ.1.ne' (hsol κ hκ (t + 1) hT) hc
  exact (hcon.continuousAt (Icc_mem_nhds ht0 (by linarith))).continuousWithinAt

end KineticRiesz.Impl.LaneW.Packet

end
