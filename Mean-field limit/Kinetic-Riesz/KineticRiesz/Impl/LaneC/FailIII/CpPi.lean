module

public import KineticRiesz.Impl.LaneC.FailIII.Endpoint
public import KineticRiesz.Impl.LaneG.FailEntAllowed

/-!
# th:failure (iii), node Fiii5 (part 5e-2): the selected centre/boost law as a density

Source l.6356-6360 ("the density of the restricted centre/boost law is `g/a_j` on the level-`j` balls").
For `q` selected groups, `(cpLaw δ j)^{⊗q}` has the Lebesgue density `Π_l rCj(C_l) rPj(P_l)` with the
restricted, renormalised radial densities `restrDens` (G's `cpLaw_eq_densLaw`).

* `pi_withDensity_ofReal_eq`: finite products of `withDensity` measures (body copied from G's staged
  `FailureRestore.pi_withDensity_ofReal`, which sits behind heavier imports);
* `pi_cpLaw_eq`: `(cpLaw δ j)^{⊗q} = volume.withDensity (Π_l rCj rPj)`.

Author C (sub-chain (iii)), reviewer B.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal

/-- Finite products of `withDensity` measures (provenance: G's `FailureRestore.pi_withDensity_ofReal`). -/
theorem pi_withDensity_ofReal_eq {α : Type*} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν]
    {ρ : α → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (N : ℕ) :
    Measure.pi (fun _ : Fin N => ν.withDensity fun x => ENNReal.ofReal (ρ x)) =
      (Measure.pi fun _ : Fin N => ν).withDensity fun Z => ENNReal.ofReal (∏ i, ρ (Z i)) := by
  have : SigmaFinite (ν.withDensity fun x => ENNReal.ofReal (ρ x)) := inferInstance
  refine Measure.pi_eq (μ := fun _ : Fin N => ν.withDensity fun x => ENNReal.ofReal (ρ x))
    fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi]
  simp_rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hρ0 _)]
  rw [lintegral_pi_prod N _ (fun _ x => ENNReal.ofReal (ρ x)) fun _ => hρm.ennreal_ofReal]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hS i)).symm

variable {d : ℕ}

theorem restrDens_nonneg {q : ℝ → ℝ} (hq : ∀ x : Pos d, 0 ≤ q ‖x‖) (r : ℝ) (x : Pos d) :
    0 ≤ restrDens q r x := by
  unfold restrDens
  refine Set.indicator_nonneg (fun y _ => div_nonneg (hq y) ?_) x
  exact setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun y _ => hq y

theorem measurable_restrDens {q : ℝ → ℝ} (hq : Continuous fun x : Pos d => q ‖x‖) (r : ℝ) :
    Measurable (restrDens q r : Pos d → ℝ) := by
  unfold restrDens
  exact (hq.measurable.div_const _).indicator Metric.isClosed_closedBall.measurableSet

/-- Fiii5 5e-2: the law of `q` selected centre/boost pairs has the product restricted density. -/
theorem pi_cpLaw_eq {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) (j q : ℕ) :
    Measure.pi (fun _ : Fin q => cpLaw δ j) =
      (volume : Measure (Fin q → Pos d × Pos d)).withDensity fun y => ENNReal.ofReal (∏ l,
        restrDens δ.rC (radIn j δ.ρC) (y l).1 * restrDens δ.rP (radIn j δ.ρP) (y l).2) := by
  have hδ' := hδ
  obtain ⟨-, -, hCs, hPs, hCpos, hC0, hPpos, hP0, -⟩ := hδ'
  have hnn : ∀ (f : ℝ → ℝ) (ρ : ℝ), (∀ x : Pos d, ‖x‖ < ρ → 0 < f ‖x‖) →
      (∀ x : Pos d, ρ ≤ ‖x‖ → f ‖x‖ = 0) → ∀ x : Pos d, 0 ≤ f ‖x‖ := fun f ρ hp h0 x => by
    rcases lt_or_ge ‖x‖ ρ with h | h
    · exact (hp x h).le
    · exact (h0 x h).ge
  have hC := restrDens_nonneg (hnn _ _ hCpos hC0) (radIn j δ.ρC)
  have hP := restrDens_nonneg (hnn _ _ hPpos hP0) (radIn j δ.ρP)
  have hCm := measurable_restrDens hCs.continuous (radIn j δ.ρC)
  have hPm := measurable_restrDens hPs.continuous (radIn j δ.ρP)
  have hr : ∀ ρ : ℝ, (1 - 1 / ((j : ℝ) + 2)) * ρ = radIn j ρ := fun _ => rfl
  rw [cpLaw_eq_densLaw hδ j, hr δ.ρC, hr δ.ρP]
  unfold densLaw
  rw [prod_withDensity hCm.ennreal_ofReal hPm.ennreal_ofReal]
  have hfun : (fun z : Pos d × Pos d => ENNReal.ofReal (restrDens δ.rC (radIn j δ.ρC) z.1) *
      ENNReal.ofReal (restrDens δ.rP (radIn j δ.ρP) z.2)) = fun z =>
      ENNReal.ofReal (restrDens δ.rC (radIn j δ.ρC) z.1 * restrDens δ.rP (radIn j δ.ρP) z.2) := by
    funext z
    rw [ENNReal.ofReal_mul (hC _)]
  rw [hfun, ← Measure.volume_eq_prod,
    pi_withDensity_ofReal_eq (ρ := fun z : Pos d × Pos d =>
        restrDens δ.rC (radIn j δ.ρC) z.1 * restrDens δ.rP (radIn j δ.ρP) z.2)
      volume ((hCm.comp measurable_fst).mul (hPm.comp measurable_snd))
      (fun z => mul_nonneg (hC _) (hP _)) q, ← volume_pi]

end KineticRiesz.Impl.LaneC.FailIII
