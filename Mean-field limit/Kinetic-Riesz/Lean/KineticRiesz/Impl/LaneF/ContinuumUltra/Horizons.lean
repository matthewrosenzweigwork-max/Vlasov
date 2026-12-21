module
public import KineticRiesz.Frozen.Shared.rieszTMax
public import Mathlib.Analysis.SpecificLimits.Basic
public import KineticRiesz.Pro.ThMainSelect

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Filter Topology
open scoped ENNReal NNReal

@[expose] noncomputable def loss (j : ℕ) : ℝ := 1 / ((j : ℝ) + 2)

theorem loss_pos (j : ℕ) : 0 < loss j := by unfold loss; positivity

theorem loss_lt_one (j : ℕ) : loss j < 1 := by
  unfold loss
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  exact (div_lt_one (by linarith)).2 (by linarith)

theorem loss_tendsto_zero : Tendsto loss atTop (𝓝 0) := by
  have he : ((fun n : ℕ => 1 / ((n : ℝ) + 1)) ∘ fun n : ℕ => n + 1) = loss := by
    funext n
    dsimp [loss]
    push_cast
    ring
  rw [← he]
  exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)

@[expose] def Dates (τ : ℝ≥0∞) (r : ℕ → ℝ) : Prop :=
  (∀ j, 0 < r j ∧ ENNReal.ofReal (r j) < τ) ∧
  ∀ T : ℝ, ENNReal.ofReal T < τ → ∀ᶠ j in atTop, T ≤ r j

theorem exists_dates {τ : ℝ≥0∞} (hτ : 0 < τ) : ∃ r, Dates τ r := by
  obtain ⟨v, -, hv, ht⟩ := exists_seq_strictMono_tendsto' hτ
  have hne (j) := (lt_of_lt_of_le (hv j).2 le_top).ne
  have hp (j) := ENNReal.toReal_pos (hv j).1.ne' (hne j)
  refine ⟨fun j => (v j).toReal, fun j => ⟨hp j, ?_⟩, fun T hT => ?_⟩
  · rw [ENNReal.ofReal_toReal (hne j)]
    exact (hv j).2
  · by_cases h : 0 ≤ T
    · filter_upwards [ht.eventually_const_lt hT] with j hj
      exact ((ENNReal.ofReal_lt_iff_lt_toReal h (hne j)).1 hj).le
    · exact Eventually.of_forall fun j => (lt_of_not_ge h).le.trans (hp j).le

noncomputable def horizon (τ : ℝ≥0∞) (j : ℕ) : ℝ :=
  if h : 0 < τ then Classical.choose (exists_dates h) j else 0

theorem horizon_spec {τ : ℝ≥0∞} (hτ : 0 < τ) : Dates τ (horizon τ) := by
  have he : horizon τ = Classical.choose (exists_dates hτ) := by
    funext j
    simp only [horizon,dite_eq_left hτ]
  rw [he]
  exact Classical.choose_spec (exists_dates hτ)

theorem horizon_pos {τ : ℝ≥0∞} (hτ : 0 < τ) (j : ℕ) : 0 < horizon τ j :=
  ((horizon_spec hτ).1 j).1

theorem horizon_lt {τ : ℝ≥0∞} (hτ : 0 < τ) (j : ℕ) :
    ENNReal.ofReal (horizon τ j) < τ := ((horizon_spec hτ).1 j).2

theorem eventually_le_horizon {τ : ℝ≥0∞} (hτ : 0 < τ) {T : ℝ} (hT : ENNReal.ofReal T < τ) :
    ∀ᶠ j in atTop, T ≤ horizon τ j := (horizon_spec hτ).2 T hT

end KineticRiesz.Impl.LaneF.ContinuumUltra
