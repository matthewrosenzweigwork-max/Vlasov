module

public import KineticRiesz.Frozen.LaneE.IsPhaseCutoff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Provider for `KineticRiesz.exists_isPhaseCutoff` (Lane E)

Exports `KineticRiesz.Impl.LaneE.exists_isPhaseCutoff`. Imported only by the frozen anchor.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KineticRiesz.Impl.LaneE

open KineticRiesz.Fluct

theorem exists_isPhaseCutoff (d : ℕ) : ∃ ψ : Phase d → ℝ, IsPhaseCutoff ψ := by
  set N : Phase d → ℝ := fun z => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 with hN
  have hNc : ContDiff ℝ ∞ N :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hNcont : Continuous N := hNc.continuous
  refine ⟨fun z => Real.smoothTransition (2 - Real.sqrt (N z)), ?_, fun z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun z hz => ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z => ?_
    rcases lt_or_ge (N z) 1 with h | h
    · have hev : ∀ᶠ z' in 𝓝 z, N z' < 1 := hNcont.continuousAt.eventually (gt_mem_nhds h)
      refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (hev.mono fun z' hz' => ?_)
      apply Real.smoothTransition.one_of_one_le
      have : Real.sqrt (N z') < 1 := by
        rw [Real.sqrt_lt' one_pos]; simpa using hz'
      linarith
    · have hne : N z ≠ 0 := by linarith
      exact Real.smoothTransition.contDiffAt.comp z
        (contDiffAt_const.sub (hNc.contDiffAt.sqrt hne))
  · apply Real.smoothTransition.one_of_one_le
    change Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ 1 at hz
    linarith
  · have hcl : IsClosed {z : Phase d | Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ 2} :=
      isClosed_le (Real.continuous_sqrt.comp hNcont) continuous_const
    refine closure_minimal (fun z hz => ?_) hcl
    by_contra hc
    apply hz
    apply Real.smoothTransition.zero_of_nonpos
    change ¬ Real.sqrt (N z) ≤ 2 at hc
    linarith

end KineticRiesz.Impl.LaneE
