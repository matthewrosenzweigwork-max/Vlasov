module

public import KineticRiesz.Impl.LaneH.Packet.FreeLim
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth

/-! # Lane H CONDITIONAL helper: lem:packet P29 (lambda -> 0 limit), dominated-convergence step
`freeLimit_of_uniform`: if the coupled time integrand `J κ t = ∫ B(V, F^κ_t(X)) d(densMeas (f^κ t))` is dominated by one integrable `g` uniformly in
`κ ∈ (0, κ0)`, is measurable in `t`, and converges pointwise (for `t > 0`) as `κ → 0+` to the free integrand `J0 t`, then the time integrals converge.
CONDITIONAL: the two proof obligations `hpt` (pointwise convergence from lem_local (3b)/(4), node S-L1) and `hdom` (uniform bound `C (1+t)^(-1-s)` from S-H4/S-H5, node S-L2) are NOT proved here; this file is never counted for P29 and is
not on the closure path until P30 discharges both.  No frozen statement. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Filter Topology KineticRiesz

variable {d : ℕ}

theorem freeLimit_of_uniform (hd : 2 ≤ d) {s : ℝ} (fam : ℝ → ℝ → Phase d → ℝ) (free : ℝ → Phase d → ℝ) {κ0 : ℝ}
    (hκ0 : 0 < κ0) (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi (0 : ℝ)))
    (hmeas : ∀ κ ∈ Ioo 0 κ0, AEStronglyMeasurable
      (fun t : ℝ => ∫ z, packetB hd z.2 (rieszFieldSmooth s (fam κ t) z.1) ∂(densMeas (fam κ t)))
      (volume.restrict (Ioi (0 : ℝ))))
    (hdom : ∀ κ ∈ Ioo 0 κ0, ∀ t ∈ Ioi (0 : ℝ),
      ‖∫ z, packetB hd z.2 (rieszFieldSmooth s (fam κ t) z.1) ∂(densMeas (fam κ t))‖ ≤ g t)
    (hpt : ∀ t ∈ Ioi (0 : ℝ), Tendsto
      (fun κ : ℝ => ∫ z, packetB hd z.2 (rieszFieldSmooth s (fam κ t) z.1) ∂(densMeas (fam κ t))) (𝓝[>] 0)
      (𝓝 (∫ z, packetB hd z.2 (rieszFieldSmooth s (free t) z.1) ∂(densMeas (free t))))) :
    Tendsto (fun κ : ℝ => ∫ t in Ioi (0 : ℝ),
        ∫ z, packetB hd z.2 (rieszFieldSmooth s (fam κ t) z.1) ∂(densMeas (fam κ t)))
      (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), ∫ z, packetB hd z.2 (rieszFieldSmooth s (free t) z.1) ∂(densMeas (free t)))) := by
  have hmem : Ioo (0 : ℝ) κ0 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hκ0
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
  · filter_upwards [hmem] with κ hκ using hmeas κ hκ
  · filter_upwards [hmem] with κ hκ
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => hdom κ hκ t ht)
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => hpt t ht)

end KineticRiesz.Impl.LaneH.Packet

end
