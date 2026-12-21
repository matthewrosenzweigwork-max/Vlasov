module
public import KineticRiesz.Pro.TailForward
public import KineticRiesz.Impl.LaneW.Packet.PointwiseFreeLimit
public import KineticRiesz.Impl.LaneW.Packet.UniformDomination
public import KineticRiesz.Impl.LaneW.Packet.MeasInTime
public import KineticRiesz.Impl.LaneH.Packet.FreeLimitUniform
public import KineticRiesz.Impl.LaneH.Packet.FreeRlim

/-! Passage from finite-time convergence to the sign of the time integral
in the packet lemma, manuscript lines 7606–7616 and 7643–7650. -/
set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH.Packet
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ContDiff
variable {d : ℕ}

open KineticRiesz.Impl.LaneW.Packet

/-- We choose the radius by free transport before choosing the coupling. -/
theorem positive_free_radius (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ r ∈ Ioo (0 : ℝ) (1 / 2), 0 < ∫ t in Ioi (0 : ℝ),
      ∫ z, packetB hd z.2 (rieszFieldSmooth s (shearDens (datum hd r) t) z.1)
        ∂(densMeas (shearDens (datum hd r) t)) := by
  obtain ⟨c, hc, hlim⟩ := tendsto_freeRlim_pos hd hs hsd
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).and
    (hlim.eventually (lt_mem_nhds hc))).exists

/-- Measurability, integrable domination, and pointwise convergence all follow
from the solution and the uniform field estimate. We retain integrability for
passage to infinite time in the moment identity. -/
theorem packet_integral_limit (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {f₀ : Phase d → ℝ} (hp : IsProbDensity f₀) (hsm : ContDiff ℝ ∞ f₀)
    (hc : HasCompactSupport f₀) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (G : ℝ → ℝ → Phase d → ℝ)
    (hg : ∀ κ ∈ Ioo 0 κ₀, ∀ T : ℝ, 0 < T → IsSmoothRieszSol s κ f₀ 0 T (G κ))
    {C : ℝ} (hF : ∀ κ ∈ Ioo 0 κ₀, ∀ t x,
      ‖rieszFieldSmooth s (G κ t) x‖ ≤ C * (1 + |t|) ^ (-(1+s))) :
    (∀ κ ∈ Ioo 0 κ₀, IntegrableOn (fun t =>
      ∫ z, packetB hd z.2 (rieszFieldSmooth s (G κ t) z.1) ∂(densMeas (G κ t))) (Ioi (0 : ℝ))) ∧
    Tendsto (fun κ : ℝ => ∫ t in Ioi (0 : ℝ),
      ∫ z, packetB hd z.2 (rieszFieldSmooth s (G κ t) z.1) ∂(densMeas (G κ t)))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ),
      ∫ z, packetB hd z.2 (rieszFieldSmooth s (shearDens f₀ t) z.1) ∂(densMeas (shearDens f₀ t)))) := by
  obtain ⟨B, hB⟩ := uniform_domination hd hs hsd hc G hg
    ⟨C, fun κ hκ t ht x => by simpa only [abs_of_nonneg ht] using hF κ hκ t x⟩
  have hi : IntegrableOn (fun t : ℝ => B * (1 + t) ^ (-(1+s))) (Ioi (0 : ℝ)) := by
    exact integrableOn_packet_dom hs B
  have hm := meas_in_time hd hs hsd hc G hg
  refine ⟨fun κ hκ => ?_, freeLimit_of_uniform hd G (shearDens f₀) hκ₀ _ hi hm hB
    (pointwise_free_limit hd hs hsd hp hsm hc hκ₀ G hg)⟩
  exact Integrable.mono' hi (hm κ hκ) ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ (fun t ht => hB κ hκ t ht)))

#print axioms positive_free_radius
#print axioms packet_integral_limit
end KineticRiesz.Impl.LaneH.Packet
