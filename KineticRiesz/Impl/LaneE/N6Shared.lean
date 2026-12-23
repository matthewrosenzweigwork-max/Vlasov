module

public import KineticRiesz.Frozen.Shared.IsRieszCharSol

/-!
# B2 / N6 (route L, PRD-37), shared pieces N6-R and N6-ρ

* `charSol_bound` (N6-R): the characteristics of an `IsRieszCharSol` starting in a ball stay in a fixed
  ball on `[0, T]`, by continuity on a compact set.
* `le_of_withDensity_le` (N6-ρ): a continuous density whose measure is `≤ R • volume` is pointwise
  `≤ R`. Applied to `density_bound` once the marginal is identified as `ρ dx`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.N6

open Set MeasureTheory Metric
open scoped NNReal ENNReal

/-- **N6-R.** Uniform bound on characteristics started in a ball. -/
theorem charSol_bound {d : ℕ} {s : ℝ} {f₀ : Phase d → ℝ} {T : ℝ} {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsRieszCharSol s f₀ T Φ) (R0 : ℝ) :
    ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : Phase d, ‖z‖ ≤ R0 → ‖Φ t z‖ ≤ R := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ closedBall (0 : Phase d) R0) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hΦ.flow_continuous.mono (prod_mono subset_rfl (subset_univ _)))
  exact ⟨C, fun t ht z hz => hC (t, z) ⟨ht, mem_closedBall_zero_iff.2 hz⟩⟩

/-- **N6-ρ.** A continuous density bounded as a measure by `R • volume` is bounded by `R`. -/
theorem le_of_withDensity_le {d : ℕ} {ρ : Pos d → ℝ} (hρ : Continuous ρ) {R : ℝ≥0}
    (h : volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ≤ (R : ℝ≥0∞) • volume) (x : Pos d) :
    ρ x ≤ R := by
  by_contra hx
  push Not at hx
  set c : ℝ := ((R : ℝ) + ρ x) / 2 with hc
  have hcR : (R : ℝ) < c := by rw [hc]; linarith
  have hcx : c < ρ x := by rw [hc]; linarith
  set V : Set (Pos d) := {y | c < ρ y} ∩ ball x 1 with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const hρ).inter isOpen_ball
  have hxV : x ∈ V := ⟨hcx, mem_ball_self one_pos⟩
  have hV0 : volume V ≠ 0 := (hVo.measure_pos volume ⟨x, hxV⟩).ne'
  have hVt : volume V ≠ ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top |>.ne
  have hVm : MeasurableSet V := hVo.measurableSet
  have h1 : ENNReal.ofReal c * volume V ≤ volume.withDensity (fun x => ENNReal.ofReal (ρ x)) V := by
    rw [withDensity_apply _ hVm, ← setLIntegral_const]
    exact setLIntegral_mono (ENNReal.measurable_ofReal.comp hρ.measurable)
      (fun y hy => ENNReal.ofReal_le_ofReal hy.1.le)
  have h2 := h1.trans (h V)
  rw [Measure.smul_apply, smul_eq_mul] at h2
  have h3 : ENNReal.ofReal c ≤ (R : ℝ≥0∞) := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 h2
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg R)] at h3
  linarith

end KineticRiesz.Impl.LaneE.N6
