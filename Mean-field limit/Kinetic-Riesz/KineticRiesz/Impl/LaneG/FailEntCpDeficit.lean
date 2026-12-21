module

public import KineticRiesz.Impl.LaneG.FailEntDeficit
public import KineticRiesz.LaneG.FailureProb

/-!
# th:failure (iv), node Fiv3 (part 5): the centre/boost law has zero deficit (lane F)

The restricted centre/boost law `cpLaw δ j` has a density bounded below on its support (the
radial profiles are continuous and positive on the open balls, hence bounded below on the closed
sub-balls of radius `(1 - 1/(j+2))ρ`). Hence its entropy deficit at that level vanishes
(source l.6434-6447: the centre/boost entropy is `O_j(1)` per group).

UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set Filter Topology ProbabilityTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- A restricted radial density is bounded below on its support. -/
theorem restrDens_ge (q : ℝ → ℝ) {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ)
    (hq : Continuous fun x : Pos d => q ‖x‖) (hpos : ∀ x : Pos d, ‖x‖ < ρ → 0 < q ‖x‖)
    (hZ : 0 < ∫ x in Metric.closedBall (0 : Pos d) r, q ‖x‖) :
    ∃ b, 0 < b ∧ ∀ x, restrDens (d := d) q r x ≠ 0 → b ≤ restrDens (d := d) q r x := by
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : Pos d) r).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hr⟩ hq.continuousOn
  have hx₀' : ‖x₀‖ < ρ := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx₀; linarith
  refine ⟨q ‖x₀‖ / ∫ x in Metric.closedBall (0 : Pos d) r, q ‖x‖, div_pos (hpos x₀ hx₀') hZ,
    fun x hx => ?_⟩
  by_cases hxB : x ∈ Metric.closedBall (0 : Pos d) r
  · rw [restrDens, Set.indicator_of_mem hxB]
    exact div_le_div_of_nonneg_right (hmin hxB) hZ.le
  · exact absurd (by rw [restrDens, Set.indicator_of_notMem hxB]) hx

/-- Fiv3 part 5: `entDef b (cpLaw δ j) = 0` at the density lower bound `b`. -/
theorem entDef_cpLaw_zero {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (j : ℕ) :
    ∃ b, 0 < b ∧ entDef volume b (cpLaw δ j) = 0 := by
  have hcp := cpLaw_eq_densLaw hδ j
  have := Failure.isProbabilityMeasure_cpLaw hδ j
  obtain ⟨hρC, hρP, hCs, hPs, hCpos, hC0, hPpos, hP0, -⟩ := hδ
  obtain ⟨hj1, hj2⟩ := restr_factor j
  have hnn : ∀ (f : ℝ → ℝ) (ρ : ℝ), (∀ x : Pos d, ‖x‖ < ρ → 0 < f ‖x‖) →
      (∀ x : Pos d, ρ ≤ ‖x‖ → f ‖x‖ = 0) → ∀ x : Pos d, 0 ≤ f ‖x‖ := fun f ρ hp h0 x => by
    rcases lt_or_ge ‖x‖ ρ with h | h
    · exact (hp x h).le
    · exact (h0 x h).ge
  set rC := (1 - 1 / ((j : ℝ) + 2)) * δ.ρC
  set rP := (1 - 1 / ((j : ℝ) + 2)) * δ.ρP
  have hZC := integral_ball_pos (d := d) δ.rC (r := rC) (mul_pos (by linarith) hρC)
    (by nlinarith) hCs.continuous (hnn _ _ hCpos hC0) hCpos
  have hZP := integral_ball_pos (d := d) δ.rP (r := rP) (mul_pos (by linarith) hρP)
    (by nlinarith) hPs.continuous (hnn _ _ hPpos hP0) hPpos
  obtain ⟨bc, hbc, hc⟩ := restrDens_ge δ.rC (r := rC) (mul_pos (by linarith) hρC).le
    (by nlinarith) hCs.continuous hCpos hZC
  obtain ⟨bp, hbp, hp⟩ := restrDens_ge δ.rP (r := rP) (mul_pos (by linarith) hρP).le
    (by nlinarith) hPs.continuous hPpos hZP
  set c := restrDens (d := d) δ.rC rC
  set p := restrDens (d := d) δ.rP rP
  have hmc : Measurable c :=
    (hCs.continuous.measurable.div_const _).indicator Metric.isClosed_closedBall.measurableSet
  have hmp : Measurable p :=
    (hPs.continuous.measurable.div_const _).indicator Metric.isClosed_closedBall.measurableSet
  set ρ : Pos d × Pos d → ℝ≥0∞ := fun z => ENNReal.ofReal (c z.1) * ENNReal.ofReal (p z.2)
    with hρdef
  have hρm : Measurable ρ := (ENNReal.measurable_ofReal.comp (hmc.comp measurable_fst)).mul
    (ENNReal.measurable_ofReal.comp (hmp.comp measurable_snd))
  have heq : cpLaw δ j = (volume : Measure (Pos d × Pos d)).withDensity ρ := by
    rw [hcp, densLaw, densLaw, prod_withDensity (f := fun z => ENNReal.ofReal (c z))
      (g := fun z => ENNReal.ofReal (p z)) (ENNReal.measurable_ofReal.comp hmc)
      (ENNReal.measurable_ofReal.comp hmp), Measure.volume_eq_prod]
  have : IsFiniteMeasure ((volume : Measure (Pos d × Pos d)).withDensity ρ) := heq ▸ inferInstance
  refine ⟨bc * bp, mul_pos hbc hbp, le_antisymm ?_ bot_le⟩
  rw [heq]
  refine (entDef_withDensity_le_of_ge volume hρm (mul_pos hbc hbp) fun z hz => ?_).trans_eq ?_
  · have h1 : ENNReal.ofReal (c z.1) ≠ 0 := left_ne_zero_of_mul hz
    have h2 : ENNReal.ofReal (p z.2) ≠ 0 := right_ne_zero_of_mul hz
    have hc1 : c z.1 ≠ 0 := fun h => h1 (by rw [h, ENNReal.ofReal_zero])
    have hp1 : p z.2 ≠ 0 := fun h => h2 (by rw [h, ENNReal.ofReal_zero])
    rw [ENNReal.ofReal_mul hbc.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hc _ hc1)) (ENNReal.ofReal_le_ofReal (hp _ hp1))
  · rw [sub_self, ENNReal.ofReal_zero, zero_mul]

end KineticRiesz.Impl.LaneG.FailEnt
