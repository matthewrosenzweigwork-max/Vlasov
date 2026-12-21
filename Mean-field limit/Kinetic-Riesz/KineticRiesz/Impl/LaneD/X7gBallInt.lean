module

public import KineticRiesz.Impl.LaneE.SingIBP

/-!
# X7g node GP.3, step (c5b): the small-ball integral of the force kernel (source l.8786-8789)

For `0 ≤ s`, `s + 1 < d`: `∫_{|y| ≤ r} |y|^{-1-s} dy → 0` as `r → 0⁺` ("which tends to zero", l.8788; the
source's `r^{d-1-s}`). Proof: the measure `|y|^{-1-s} dy` is finite on the unit ball (E/A's local
integrability of `K_s`), so its value on `closedBall 0 r` tends to its value on `{0}`, which is `0`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- **GP.3c5b (small-ball integral).** -/
theorem tendsto_lintegral_closedBall_rpow {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) :
    Tendsto (fun r : ℝ => ∫⁻ y in closedBall (0 : Pos d) r, ENNReal.ofReal (‖y‖ ^ (-(s + 1))))
      (𝓝[>] 0) (𝓝 0) := by
  have hd : 1 ≤ d := LaneE.SingIBP.one_le_d_of hs0 hsd
  set F : Pos d → ℝ≥0∞ := fun y => ENNReal.ofReal (‖y‖ ^ (-(s + 1))) with hFdef
  have hFK : ∀ y : Pos d, y ≠ 0 → F y = ‖rieszForce s y‖ₑ := fun y hy => by
    have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hK : ‖rieszForce s y‖ = ‖y‖ ^ (-(s + 1)) := by
      unfold rieszForce
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
        ← Real.rpow_neg hr.le, show -(s + 1) = -(s + 2) + 1 by ring, Real.rpow_add_one hr.ne']
    show ENNReal.ofReal (‖y‖ ^ (-(s + 1))) = _
    rw [← hK, ofReal_norm]
  set ν : Measure (Pos d) := volume.withDensity F with hν
  have hνB : ∀ r : ℝ, ν (closedBall 0 r) = ∫⁻ y in closedBall (0 : Pos d) r, F y := fun r =>
    withDensity_apply F measurableSet_closedBall
  have hfin : ν (cthickening 1 ({0} : Set (Pos d))) ≠ ∞ := by
    rw [cthickening_singleton _ zero_le_one, hνB]
    have hi : IntegrableOn (rieszForce (d := d) s) (closedBall 0 1) :=
      (LaneA.locallyIntegrable_rieszForce hd hs0 hsd).integrableOn_isCompact (isCompact_closedBall 0 1)
    have hfi := hi.2
    rw [HasFiniteIntegral] at hfi
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) hfi)
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ y ∂(volume : Measure (Pos d)), y ≠ 0 := LaneE.SingIBP.ae_ne_zero hd
    filter_upwards [ae_restrict_of_ae hne] with y hy
    exact hFK y hy
  have h0 : ν {0} = 0 := by
    rw [hν, withDensity_apply F (measurableSet_singleton 0)]
    have : Nontrivial (Pos d) := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      infer_instance
    exact setLIntegral_measure_zero _ _ (measure_singleton 0)
  have ht := tendsto_measure_cthickening_of_isClosed (μ := ν) ⟨1, one_pos, hfin⟩ isClosed_singleton
  rw [h0] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [cthickening_singleton _ (le_of_lt hr), hνB]

end KineticRiesz.Impl.LaneD.X7g
