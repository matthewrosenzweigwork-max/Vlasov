module

public import KineticRiesz.LaneG.FailureLawGen

/-!
# th:round, node TR8 (generic layer): the rounded construction law as a measure

Source l.6943-6981 (Step 1: pairs with staggered closest-approach times `s_i`, conditioned on the
event `𝒜`), l.7019-7020 (the exact trajectory in the tube, unique and measurable), and the data
eq:two (`Z(-h)` or `S Z(h)`, uniform relabelling, l.5777-5779) with `h = N^{-a}` (`stepH a N`).
The pair parameter law `ρ`, the event `𝒜` (`allowed`, TR10a/TR10b) and the time-zero map `X` of the
Step 1 trajectory (TR11) are inputs; the concrete choices are plugged in later, as in th:failure
(F6a/F6b-1 → F6b-2). Exports: `roundCentralLaw`, `roundLawGen`, symmetry, probability.

Note: in the pinned Mathlib, `Measure.map` of a function that is not a.e. measurable is a Dirac mass
(not `0`), so probability needs no measurability of `X`; consumers that evaluate the law on sets
(`Measure.map_apply`) must still prove `X` measurable (TR11).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Round

open MeasureTheory Set ProbabilityTheory KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- Time-zero law of the rounded construction (l.6946-6981, l.7019-7020): `n` independent pair
parameter lists with law `ρ`, conditioned on the event `𝒜` (`allowed`), mapped by the time-zero map
`X` of the Step 1 exact trajectory. -/
@[expose] def roundCentralLaw {n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure Θ)
    (allowed : (Fin n → Θ) → Prop) (X : (Fin n → Θ) → Config d (2 * n)) :
    Measure (Config d (2 * n)) :=
  ((Measure.pi fun _ : Fin n => ρ)[|{ω | allowed ω}]).map X

/-- The rounded law (eq:two with `h = N^{-a}`): data `Z(-h)` or `S Z(h)` of the exact motion with
coupling `lam`, then uniform relabelling. -/
@[expose] def roundLawGen {n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (s lam a : ℝ) (ρ : Measure Θ)
    (allowed : (Fin n → Θ) → Prop) (X : (Fin n → Θ) → Config d (2 * n)) :
    Measure (Config d (2 * n)) :=
  eqTwoLaw (srcS d) (roundCentralLaw ρ allowed X)
    (exactFlowAt (odeField s lam) (-stepH a (2 * n)) (stepH a (2 * n)) (-stepH a (2 * n)))
    (exactFlowAt (odeField s lam) (-stepH a (2 * n)) (stepH a (2 * n)) (stepH a (2 * n)))

theorem isSymmetric_roundLawGen {n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (s lam a : ℝ)
    (ρ : Measure Θ) (allowed : (Fin n → Θ) → Prop) (X : (Fin n → Θ) → Config d (2 * n)) :
    IsSymmetric (roundLawGen s lam a ρ allowed X) :=
  isSymmetric_eqTwoLaw _ _ _ _

theorem isProbabilityMeasure_roundCentralLaw {n : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (ρ : Measure Θ) [IsProbabilityMeasure ρ] (allowed : (Fin n → Θ) → Prop)
    (X : (Fin n → Θ) → Config d (2 * n))
    (hpos : Measure.pi (fun _ : Fin n => ρ) {ω | allowed ω} ≠ 0) :
    IsProbabilityMeasure (roundCentralLaw ρ allowed X) := by
  have := cond_isProbabilityMeasure hpos
  rw [roundCentralLaw]
  infer_instance

theorem isProbabilityMeasure_roundLawGen {n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (s lam a : ℝ)
    (ρ : Measure Θ) [IsProbabilityMeasure ρ] (allowed : (Fin n → Θ) → Prop)
    (X : (Fin n → Θ) → Config d (2 * n))
    (hpos : Measure.pi (fun _ : Fin n => ρ) {ω | allowed ω} ≠ 0) :
    IsProbabilityMeasure (roundLawGen s lam a ρ allowed X) := by
  have := isProbabilityMeasure_roundCentralLaw ρ allowed X hpos
  exact isProbabilityMeasure_eqTwoLaw _ _ _ _

end KineticRiesz.Impl.LaneG.Round
