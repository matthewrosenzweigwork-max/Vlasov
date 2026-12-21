module

public import KineticRiesz.Impl.LaneH.GavgFlow

/-!
# B2 / X5b part 2a (route L, PRD-37): sign and uniform support of a smooth solution

For a smooth solution `f` (κ = 1) on `[0,b]` with characteristic flow `Φ`, nonnegative compactly supported
data propagate: `f_t ≥ 0` and `f_t` vanishes off a fixed ball, uniformly in `t ∈ [0,b]`.
Reuses H's staged `charFlow_eq_flow` (`f_t ∘ Y_t = f₀`, `Y_t` invertible, `Y` jointly continuous).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5b

open Set MeasureTheory

variable {d : ℕ}

theorem sol_nonneg_and_support {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} (hf₀0 : ∀ z, 0 ≤ f₀ z) (hf₀c : HasCompactSupport f₀) {b : ℝ} (hb : 0 < b)
    {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) :
    ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) b, (∀ z, 0 ≤ f t z) ∧ ∀ z, f t z ≠ 0 → ‖z‖ ≤ R := by
  obtain ⟨Y, Yi, hYc, -, hinv, hconst, -⟩ := LaneH.charFlow_eq_flow hs hb le_rfl hb.le hf hΦ
  have hK : IsCompact (Icc (0 : ℝ) b ×ˢ tsupport f₀) := isCompact_Icc.prod hf₀c
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hYc.continuousOn
  refine ⟨R, fun t ht => ⟨fun z => ?_, fun z hz => ?_⟩⟩
  · rw [← (hinv t).2 z, hconst t ht]; exact hf₀0 _
  · rw [← (hinv t).2 z] at hz ⊢
    rw [hconst t ht] at hz
    exact hR (t, Yi t z) ⟨ht, subset_tsupport _ hz⟩
