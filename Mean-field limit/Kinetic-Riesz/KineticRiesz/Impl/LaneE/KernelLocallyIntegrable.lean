module

public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Impl.LaneA.KernelGradBound

/-!
# Provider for `KineticRiesz.kernel_locallyIntegrable` (Lane E)

Exports `KineticRiesz.Impl.LaneE.kernel_locallyIntegrable`. Imported only by the frozen anchor. Consumes A's `lintegral_ball_kernel_lt_top`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE

theorem kernel_locallyIntegrable {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) : LocallyIntegrable K := by
  have hmeas : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have hnear : IntegrableOn K (ball (0 : Pos d) 1) volume :=
    ⟨hmeas.aestronglyMeasurable, KineticRiesz.LaneA.lintegral_ball_kernel_lt_top hd hK2 hKb hr⟩
  intro x
  refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
  have hfar : IntegrableOn K (ball x 1 \ ball (0 : Pos d) 1) volume := by
    refine Measure.integrableOn_of_bounded (M := CK)
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
    have h1 : 1 ≤ ‖y‖ := by
      have := hy.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
    have h0 := (hKb 0 (by norm_num)).2 y h1
    rwa [norm_iteratedFDeriv_zero] at h0
  exact (hnear.union hfar).mono_set (fun y hy => by
    by_cases h : y ∈ ball (0 : Pos d) 1
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩)

end KineticRiesz.Impl.LaneE
