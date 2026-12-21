module

public import KineticRiesz.Impl.Deletion
public import KineticRiesz.Impl.LaneH.Clouds

/-!
# lem:gavg v3, node G12: the constant `C₀(η)` and `IsProbabilityMeasure π` (author H)

Source l.7677-7679 ("Impose separation `8B` and eq:count with `L` in place of `N`, for fixed `η`. Denote this
conditional distribution of the parameters by `π`") and l.6180 (eq:count, constant `C₀`).

* `etaBound`: a sup bound `M_η` of the restricted centre density `c_η` (choice of a bound that exists);
* `gavgC₀ d pk c η = max (delC₀ M_η d) 1`, at least the deletion threshold of `Impl.Deletion` at that bound, so
  `gavgC₀ η > 0` (the anchor's `∀ η, 0 < C₀ η`);
* `gavg_isProbabilityMeasure`: for `0 < η < 1`, `π` with the anchor's arguments is eventually a probability
  measure.

Consumers: the assembly (`C₀` witness, `IsProbabilityMeasure π` clauses) and G7/G8/G10 (deletion bounds
at this `C₀`).
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory Filter Topology KineticRiesz KineticRiesz.LaneH

variable {d : ℕ}

/-- A sup bound of `c_η = restrictDensity (restrictRadius pk η) c`, when one exists. -/
@[expose] def etaBound (positiveKind : Bool) (c : Pos d → ℝ) (η : ℝ) : ℝ :=
  Classical.epsilon fun M : ℝ => ∀ x, restrictDensity (restrictRadius positiveKind η) c x ≤ M

/-- The constant of eq:count used at stage `η`: lane G's deletion threshold at the bound `M_η`. -/
@[expose] def gavgC₀ (d : ℕ) (positiveKind : Bool) (c : Pos d → ℝ) (η : ℝ) : ℝ :=
  max (KineticRiesz.Impl.Deletion.delC₀ (etaBound positiveKind c η) d) 1

theorem gavgC₀_pos (positiveKind : Bool) (c : Pos d → ℝ) (η : ℝ) :
    0 < gavgC₀ d positiveKind c η :=
  lt_of_lt_of_le one_pos (le_max_right _ _)

theorem delC₀_le_gavgC₀ (positiveKind : Bool) (c : Pos d → ℝ) (η : ℝ) :
    KineticRiesz.Impl.Deletion.delC₀ (etaBound positiveKind c η) d ≤ gavgC₀ d positiveKind c η :=
  le_max_left _ _

theorem etaBound_spec {positiveKind : Bool} {c : Pos d → ℝ} (hc : RadialKind positiveKind c)
    (η : ℝ) : ∀ x, restrictDensity (restrictRadius positiveKind η) c x ≤ etaBound positiveKind c η := by
  have h : ∃ M : ℝ, ∀ x, restrictDensity (restrictRadius positiveKind η) c x ≤ M :=
    KineticRiesz.Impl.Deletion.restrictDensity_kind_bddAbove positiveKind _ c hc.2.2.1 hc.2.2.2
  exact Classical.epsilon_spec h

/-- **G12.** For `0 < η < 1` the parameter law of the anchor is eventually a probability measure. -/
theorem gavg_isProbabilityMeasure (hd : 1 ≤ d) {positiveKind : Bool} {c p : Pos d → ℝ}
    (hc : RadialKind positiveKind c) (hp : RadialKind positiveKind p) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) (D : ℝ) (hD : 1 / (d : ℝ) < D) :
    ∀ᶠ L : ℕ in atTop, IsProbabilityMeasure
      (paramLaw L (restrictDensity (restrictRadius positiveKind η) c)
        (restrictDensity (restrictRadius positiveKind η) p) ((L : ℝ) ^ (-D))
        (gavgC₀ d positiveKind c η) (2 * restrictRadius positiveKind η + 1)) :=
  KineticRiesz.Impl.Deletion.paramLaw_eventually_isProbabilityMeasure hd _ _
    (hc.isProbDens_restrict hη0 hη1) (hp.isProbDens_restrict hη0 hη1) (etaBound_spec hc η) D hD _
    (delC₀_le_gavgC₀ positiveKind c η)

end KineticRiesz.Impl.LaneH
