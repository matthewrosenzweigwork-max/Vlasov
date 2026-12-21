module

public import KineticRiesz.LaneG.FailureLawData
public import KineticRiesz.Frozen.LaneG.LemPerturb
public import KineticRiesz.Frozen.LaneG.IsSec5CapData
public import KineticRiesz.Impl.Deletion

/-!
# th:failure: admissibility of the numerical bundle `δ : FailData d` (`IsFailData`)

Internal helper predicate (never a th:failure binder). Only conditions on the numbers in `δ`:
smoothness, support, normalisation, cap conditions (l.5820-5853, 6132-6138), support disjointness
from the `S`-image (l.6146-6150), allowed-set constants (l.6160-6181), `D, H` (l.6160-6167).
No condition on any law. Non-vacuity (`∃ δ, IsFailData d s δ` on the whole th:failure range) is F5's.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz.LaneG
open scoped ENNReal

variable {d : ℕ}

/-- The neighbourhood of the reference triple given by the sealed `lem_perturb` (`d = 1`), and `∅`
otherwise. -/
@[expose] def tripleNbhd (d : ℕ) (s : ℝ) : Set (Config d 3) :=
  open Classical in
  if h : ((0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) ∧ d = 1 then
    Classical.choose ((lem_perturb d s h.1).2 h.2)
  else ∅

/-- Limiting incoming velocities a member can have (support of `U₋`). -/
@[expose] def failUSupport (δ : FailData d) (s : ℝ) : Set (Pos d) :=
  if 2 ≤ d then
    {u | ∃ p ∈ tsupport δ.π, ∃ n : Pos d, ‖n‖ = 1 ∧ n ∈ tsupport δ.g ∧ (u = p • n ∨ u = -(p • n))}
  else {u | ∃ Y ∈ tsupport δ.χ, ∃ a : Fin 3, u = tripleU s (meanZeroLift Y) a}

/-- Admissibility of the numerical data of the construction. -/
@[expose] def IsFailData (d : ℕ) (s : ℝ) (δ : FailData d) : Prop :=
  -- centre and boost: smooth radial densities, positive on the open ball, zero outside
  0 < δ.ρC ∧ 0 < δ.ρP ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Pos d => δ.rC ‖x‖) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : Pos d => δ.rP ‖v‖) ∧
  (∀ x : Pos d, ‖x‖ < δ.ρC → 0 < δ.rC ‖x‖) ∧ (∀ x : Pos d, δ.ρC ≤ ‖x‖ → δ.rC ‖x‖ = 0) ∧
  (∀ v : Pos d, ‖v‖ < δ.ρP → 0 < δ.rP ‖v‖) ∧ (∀ v : Pos d, δ.ρP ≤ ‖v‖ → δ.rP ‖v‖ = 0) ∧
  (∫ x : Pos d, δ.rC ‖x‖) = 1 ∧ (∫ v : Pos d, δ.rP ‖v‖) = 1 ∧
  -- pairs (d ≥ 2): `p`, cap law of `n₋` about `e_d` (rotations fixing `e_d`), `u₀`
  (∀ hd : 2 ≤ d,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) δ.π ∧ (∀ x, 0 ≤ δ.π x) ∧ (∫ x, δ.π x) = 1 ∧
    HasCompactSupport δ.π ∧ tsupport δ.π ⊆ Ioi 0 ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) δ.ϑ ∧ (∀ x, 0 ≤ δ.ϑ x) ∧ (∫ x, δ.ϑ x) = 1 ∧
    HasCompactSupport δ.ϑ ∧
    ∃ ε : ℝ, IsSec5CapData (srcS d) δ.g ε
      (Metric.ball (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) ε)
      {R | R (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
        EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1}) ∧
  -- triples (d = 1): smooth law of the mean-zero central phase near the reference, inside the
  -- `lem_perturb` neighbourhood, invariant under velocity reversal, `U₋` support disjoint from `-U₋`
  (d = 1 →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) δ.χ ∧ (∀ Y, 0 ≤ δ.χ Y) ∧ (∫ Y, δ.χ Y) = 1 ∧
    HasCompactSupport δ.χ ∧ meanZeroLift '' tsupport δ.χ ⊆ tripleNbhd d s ∧
    (∀ Y, δ.χ (fun a => ((Y a).1, -(Y a).2)) = δ.χ Y) ∧
    ∀ u ∈ failUSupport δ s, ∀ u' ∈ failUSupport δ s, u ≠ -u') ∧
  -- disjointness of the support of `C + P + U₋` from its `S`-image (l.6146-6150)
  (∀ C C' P P' : Pos d, ∀ u ∈ failUSupport δ s, ∀ u' ∈ failUSupport δ s,
    ‖C‖ ≤ δ.ρC → ‖C'‖ ≤ δ.ρC → ‖P‖ ≤ δ.ρP → ‖P'‖ ≤ δ.ρP → C + P + u ≠ srcS d (C' + P' + u')) ∧
  -- allowed set (lem_perturb constants; eq:count constant above B's deletion constant for the
  -- restricted centre density; four balls for `s = 0`)
  0 < δ.C₀ ∧ 2 * δ.ρC < δ.R₀ ∧
  (0 < s → ∃ M : ℝ, (∀ x : Pos d, δ.rC ‖x‖ ≤ M) ∧
    KineticRiesz.Impl.Deletion.delC₀
      (M / ∫ x in Metric.closedBall (0 : Pos d) (δ.ρC / 2), δ.rC ‖x‖) d ≤ δ.C₀) ∧
  (s = 0 → 0 < δ.ρ₄ ∧ 0 < δ.r ∧ δ.r + δ.ρ₄ < δ.ρC / 2 ∧ 0 < δ.c₄ ∧
    ∀ hd : 2 ≤ d, ∀ j : Fin d, (j.val = 0 ∨ j.val = d - 1) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      δ.c₄ < ∫ x in Metric.closedBall ((σ * δ.r) • EuclideanSpace.single j (1 : ℝ)) δ.ρ₄, δ.rC ‖x‖) ∧
  -- scales `B = N^{-D}`, `h = N^{-H}`
  (0 < s → 1 / (d : ℝ) < δ.D ∧ δ.D < δ.H ∧ δ.H < 1 / s) ∧ (s = 0 → δ.D = 3 ∧ δ.H = 1000)

end KineticRiesz.Impl.LaneG.Failure
