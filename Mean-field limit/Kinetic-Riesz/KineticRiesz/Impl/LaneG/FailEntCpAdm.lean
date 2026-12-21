module

public import KineticRiesz.Impl.LaneG.FailEntInternalAdm

/-!
# th:failure (iv), node Fiv2 (part d2c-4): centre/boost law bound from `IsFailData` (lane F)

Source: sec:jointentropy, l.6434-6440 (bounded centre/boost density per group).

* `ballMass_pos`: a positive radial density, positive on the open ball of radius `ρ`, gives
  positive mass to every closed ball of radius `r ∈ (0, ρ)` about the origin;
* `exists_cpLaw_le`: under `IsFailData`, the restricted law `cpLaw δ j` is at most a constant times
  Lebesgue measure on the two restriction balls (discharges every hypothesis of `cpLaw_le`).

Proof-internal helpers for th:failure; no frozen statement. Unconditional.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open MeasureTheory Set ProbabilityTheory KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- Positive mass of a closed ball under a radial density that is positive on the open ball of
radius `ρ > r`. -/
theorem ballMass_pos (f : ℝ → ℝ) {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hf : Continuous fun x : Pos d => f ‖x‖) (hpos : ∀ x : Pos d, ‖x‖ < ρ → 0 < f ‖x‖) :
    0 < ((volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (f ‖x‖))
      (Metric.closedBall (0 : Pos d) r) := by
  rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet,
    setLIntegral_pos_iff (f := fun x : Pos d => ENNReal.ofReal (f ‖x‖))
      (ENNReal.measurable_ofReal.comp hf.measurable)]
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : Pos d) hr) (measure_mono ?_)
  intro x hx
  have hx' : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
  refine ⟨?_, Metric.ball_subset_closedBall hx⟩
  simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact hpos x (hx'.trans hrρ)

/-- Fiv2d2c-4: under `IsFailData`, `cpLaw δ j ≤ K · volume` on the two restriction balls. -/
theorem exists_cpLaw_le {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A, MeasurableSet A → cpLaw δ j A ≤ ENNReal.ofReal K *
      volume (A ∩ Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
          Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP)) := by
  obtain ⟨Mc, Mp, hMc, hMp, hc, hpb⟩ := exists_bound_rC_rP hδ
  obtain ⟨hρC, hρP, hCs, hPs, hCpos, -, hPpos, -⟩ := hδ
  have hj0 : 0 < 1 - 1 / ((j : ℝ) + 2) := by
    have : 1 / ((j : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    linarith
  have hj1 : 1 - 1 / ((j : ℝ) + 2) < 1 := by
    have : 0 < 1 / ((j : ℝ) + 2) := by positivity
    linarith
  have h1 := ballMass_pos δ.rC (mul_pos hj0 hρC) (by nlinarith) hCs.continuous hCpos
  have h2 := ballMass_pos δ.rP (mul_pos hj0 hρP) (by nlinarith) hPs.continuous hPpos
  have hB : 0 < (((volume : Measure (Pos d)).withDensity fun x => ENNReal.ofReal (δ.rC ‖x‖)).prod
        ((volume : Measure (Pos d)).withDensity fun v => ENNReal.ofReal (δ.rP ‖v‖)))
        (Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρC) ×ˢ
          Metric.closedBall (0 : Pos d) ((1 - 1 / ((j : ℝ) + 2)) * δ.ρP)) := by
    rw [Measure.prod_prod]; exact ENNReal.mul_pos h1.ne' h2.ne'
  obtain ⟨p, -, hp0, hpB⟩ := ENNReal.lt_iff_exists_real_btwn.1 hB
  have hp : 0 < p := ENNReal.ofReal_pos.1 hp0
  exact ⟨p⁻¹ * (Mc * Mp), by positivity, cpLaw_le δ j hMc hp hc hpb hpB.le⟩

end KineticRiesz.Impl.LaneG.FailEnt
