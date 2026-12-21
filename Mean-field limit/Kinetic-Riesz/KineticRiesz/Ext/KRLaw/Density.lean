module
public import KineticRiesz.Ext.KRLaw.Translate

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}

open KineticRiesz.Impl.LaneG.FailEnt

/-- Uniform in the compact exhaustion, using the half-radius lower bound of FailureNearFieldMean. -/
theorem radial_le (f : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hc : Continuous (fun x : Pos d => f ‖x‖))
    (hp : ∀ x : Pos d, ‖x‖ < R → 0 < f ‖x‖)
    (hz : ∀ x : Pos d, R ≤ ‖x‖ → f ‖x‖ = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
      let C := densLaw (restrDens (d := d) f ((1 - 1 / ((j : ℝ) + 2)) * R))
      IsProbabilityMeasure C ∧ C ≤ ENNReal.ofReal M • volume := by
  have hnn : ∀ x : Pos d, 0 ≤ f ‖x‖ := fun x => by
    rcases lt_or_ge ‖x‖ R with h | h
    · exact (hp x h).le
    · exact (hz x h).ge
  have hcs : HasCompactSupport fun x : Pos d => f ‖x‖ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) fun x hx => by
      apply hz
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
  obtain ⟨Mc, hMc⟩ := hc.bddAbove_range_of_hasCompactSupport hcs
  have hMcx : ∀ x : Pos d, f ‖x‖ ≤ Mc := fun x => hMc ⟨x,rfl⟩
  have hMc0 := (hnn 0).trans (hMcx 0)
  have hZ₀ := integral_ball_pos (d := d) f (r := R / 2) (by positivity)
    (by linarith) hc hnn hp
  set Z₀ : ℝ := ∫ x in Metric.closedBall (0 : Pos d) (R / 2), f ‖x‖
  refine ⟨Mc / Z₀, div_nonneg hMc0 hZ₀.le, fun j => ?_⟩
  set r : ℝ := (1 - 1 / ((j : ℝ) + 2)) * R
  have hr2 : R / 2 ≤ r := by
    have := mul_le_mul_of_nonneg_right (restr_factor j).1 hR.le
    linarith
  have hZle : Z₀ ≤ ∫ x in Metric.closedBall (0 : Pos d) r, f ‖x‖ :=
    setIntegral_mono_set (hc.integrable_of_hasCompactSupport hcs).integrableOn
      (ae_of_all _ fun x => hnn x) (Metric.closedBall_subset_closedBall hr2).eventuallyLE
  refine ⟨Impl.Deletion.isProbabilityMeasure_densLaw
    (isProbDens_restrDens f hc hnn (hZ₀.trans_le hZle)), ?_⟩
  have hle : ∀ x : Pos d, restrDens f r x ≤ Mc / Z₀ := fun x =>
    restrDens_le f hMcx hMc0 hZ₀ hZle x
  exact Measure.le_iff'.2 fun A => by
    simpa [Measure.smul_apply, smul_eq_mul] using Impl.Deletion.densLaw_le _ hle A

theorem both_le (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ j h i t, (params δ j).map (fun q => broken h q i t) ≤
        ENNReal.ofReal M • volume) ∧
      (∀ j i o, (params δ j).map (fun q => velocity q i o) ≤ ENNReal.ofReal M • volume) := by
  obtain ⟨hC,hP,hCs,hPs,hCp,hCz,hPp,hPz,-,-,hpair,-⟩ := id hδ
  obtain ⟨-, hπ0, hπ1, -, -, -, hϑ0, hϑ1, -, ε, hcap⟩ := hpair hd
  obtain ⟨-, -, -, -, hg0, -, hg1, -⟩ := hcap
  have := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g hπ0 hπ1 hϑ0 hϑ1 hg0 hg1
  obtain ⟨K,hK,hc⟩ := radial_le δ.rC hC hCs.continuous hCp hCz
  obtain ⟨L,hL,hp⟩ := radial_le δ.rP hP hPs.continuous hPp hPz
  refine ⟨max K L,hK.trans (le_max_left _ _), ?_, ?_⟩
  · intro j h i t
    rw [params, cpLaw_eq_densLaw hδ j]
    have := (hc j).1
    have := (hp j).1
    refine center_map_le _ _ _ ((hc j).2.trans ?_) _ (broken_meas _ _ _) ?_
    · intro S; rw [Measure.smul_apply, Measure.smul_apply]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) bot_le
    · intro x p q; simp [broken,velocity]
  · intro j i o
    rw [params, cpLaw_eq_densLaw hδ j]
    have := (hc j).1
    have := (hp j).1
    refine boost_map_le _ _ _ ((hp j).2.trans ?_) _ (velocity_meas _ _) ?_
    · intro S; rw [Measure.smul_apply, Measure.smul_apply]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) bot_le
    · intro x p q; simp [velocity]

theorem broken_le (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j h i t,
      (params δ j).map (fun q => broken h q i t) ≤ ENNReal.ofReal M • volume := by
  obtain ⟨M,hM,h,-⟩ := both_le hd hδ
  exact ⟨M,hM,h⟩

end KineticRiesz.Pro.Round
