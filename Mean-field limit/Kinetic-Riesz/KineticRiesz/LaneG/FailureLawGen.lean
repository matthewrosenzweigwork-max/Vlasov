module

public import KineticRiesz.LaneG.FailureLaw
public import KineticRiesz.Frozen.LaneG.GrpConfig
public import KineticRiesz.Frozen.LaneG.IsAllowedCenters
public import KineticRiesz.Frozen.LaneG.IsCFSolutionIcc
public import KineticRiesz.Frozen.LaneG.StepH
public import KineticRiesz.Frozen.LaneG.SrcS
public import KineticRiesz.Frozen.Shared.odeField
public import Mathlib.Probability.ConditionalProbability

/-!
# th:failure, node F6b (part 1): the construction law Q° from group data

Source l.6139-6200 (sec:many): `N = mn`, `n` independent groups, conditioned on the allowed set;
the configuration at the central time is `grpConfig C P w 0` (l.6205-6206); the data are the exact
motion at `−h` or `S`(exact motion at `h`), eq:two (l.5777-5779), with `h = stepH H N`.
The group data (law of centre/boost `cp`, internal parameter law `θ`, internal orbit map `W`, the
allowed predicate) are inputs here; F6b part 2 fixes them (pairs: `pairParamLaw` + orbit choice;
triples: the central-phase law).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set ProbabilityTheory KineticRiesz.LaneG
open scoped ENNReal

variable {d : ℕ}

/-- Exact motion at time `t` on `[a,b]`: the value of a collision-free solution through `Z` at time
`0` (unique under the hypotheses of lem:perturb), and `Z` itself when there is none. -/
@[expose] def exactFlowAt {N : ℕ} (F : Config d N → Config d N) (a b t : ℝ) (Z : Config d N) :
    Config d N :=
  open Classical in
  if h : ∃ x, IsCFSolutionIcc F a b Z x then Classical.choose h t else Z

/-- Law of the central configuration: `n` i.i.d. groups `((C,P), θ)`, conditioned on the allowed
predicate for the centres and boosts, mapped to `grpConfig C P (W ∘ θ) 0`. -/
@[expose] def centralLaw {m n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (cp : Measure (Pos d × Pos d))
    (θ : Measure Θ) (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop)
    (W : Θ → ℝ → Config d m) : Measure (Config d (m * n)) :=
  ((Measure.pi fun _ : Fin n => cp.prod θ)[|{ω | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)}]).map
    fun ω => grpConfig (fun i => (ω i).1.1) (fun i => (ω i).1.2) (fun i => W (ω i).2) 0

/-- The construction law Q°_N (eq:two after conditioning and permuting), coupling `lam`,
`h = stepH H N`. -/
@[expose] def failLawGen {m n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (s lam H : ℝ)
    (cp : Measure (Pos d × Pos d)) (θ : Measure Θ)
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop) (W : Θ → ℝ → Config d m) :
    Measure (Config d (m * n)) :=
  eqTwoLaw (srcS d) (centralLaw cp θ allowed W)
    (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n)) (-stepH H (m * n)))
    (exactFlowAt (odeField s lam) (-stepH H (m * n)) (stepH H (m * n)) (stepH H (m * n)))

theorem isSymmetric_failLawGen {m n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (s lam H : ℝ)
    (cp : Measure (Pos d × Pos d)) (θ : Measure Θ)
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop) (W : Θ → ℝ → Config d m) :
    IsSymmetric (failLawGen s lam H cp θ allowed W) :=
  isSymmetric_eqTwoLaw _ _ _ _

theorem isProbabilityMeasure_centralLaw {m n : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (cp : Measure (Pos d × Pos d)) [IsProbabilityMeasure cp] (θ : Measure Θ) [IsProbabilityMeasure θ]
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop) (W : Θ → ℝ → Config d m)
    (hpos : Measure.pi (fun _ : Fin n => cp.prod θ)
      {ω | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)} ≠ 0) :
    IsProbabilityMeasure (centralLaw cp θ allowed W) := by
  have := cond_isProbabilityMeasure hpos
  rw [centralLaw]
  infer_instance

/-- Q° is a probability law as soon as the allowed event has positive probability (B's
`allowed_tendsto_one` / `allowed_pos_cond_tendsto_one` give this eventually in `n`). -/
theorem isProbabilityMeasure_failLawGen {m n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (s lam H : ℝ)
    (cp : Measure (Pos d × Pos d)) [IsProbabilityMeasure cp] (θ : Measure Θ) [IsProbabilityMeasure θ]
    (allowed : (Fin n → Pos d) → (Fin n → Pos d) → Prop) (W : Θ → ℝ → Config d m)
    (hpos : Measure.pi (fun _ : Fin n => cp.prod θ)
      {ω | allowed (fun i => (ω i).1.1) (fun i => (ω i).1.2)} ≠ 0) :
    IsProbabilityMeasure (failLawGen s lam H cp θ allowed W) := by
  have := isProbabilityMeasure_centralLaw cp θ allowed W hpos
  exact isProbabilityMeasure_eqTwoLaw _ _ _ _

/-- On data with a collision-free solution, `exactFlowAt` is that solution (any one). -/
theorem exactFlowAt_spec {N : ℕ} {F : Config d N → Config d N} {a b : ℝ} {Z : Config d N}
    (h : ∃ x, IsCFSolutionIcc F a b Z x) :
    IsCFSolutionIcc F a b Z (fun t => exactFlowAt F a b t Z) := by
  simp only [exactFlowAt, h, ↓reduceDIte]
  exact Classical.choose_spec h

end KineticRiesz.Impl.LaneG.Failure
