module

public import KineticRiesz.LaneG.FailurePairData

/-!
# th:failure, RC-1: a pair witness with `2 ρ₄ < r` (`d ≥ 2`)

LANES 76 / `Workers/R/REVIEW_G_THFAILURE.md` RC-1. The source asks for "fixed small balls about `± r e_1` and `± r e_d`, strictly
inside the centre ball" (l.6173-6175) and uses `eq:anglelog` throughout the ball (l.6729-6730), which needs the ball radius `ρ₄` below
`r · n₊,₁` with `n₊,₁ > 7/8`; the coordinator's ruling is the sufficient strict condition `2 ρ₄ < r` as an explicit antecedent of the
`hDens` premise of the conditional th:failure provider. The staged `pairBundle` has `r = κ/8` and `ρ₄ = κ/16`, i.e. `2 ρ₄ = r`, so it does
not meet the strict condition.

`pairBundleSmall` changes exactly two fields of `pairBundle`, `ρ₄ := κ/32` and the matching four-ball constant `c₄`; every other field
is definitionally that of `pairBundle`. `isFailData_pairBundleSmall` proves all 19 clauses of `IsFailData` on the pair range (the 18
clauses that do not mention `ρ₄`, `c₄` are reused from the staged `isFailData_pairBundle`; the `s = 0` clause is re-proved with
`fourBall_mass32`, the radius-`κ/32` copy of the staged `fourBall_mass`). `exists_isFailData_pairs_small` is the witness for the provider.
`IsFailData` and `FailData` are not edited. Unconditional. Author G; reviewer R.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set KineticRiesz.LaneG

variable {d : ℕ}

/-- `fourBall_mass` with radius `κ/32` in place of `κ/16`: each of the four balls about `± r e_j` (`‖c0‖ = r = κ/8`) carries more
centre mass than half the radial density at the outer radius `r + κ/32` times the ball volume. -/
theorem fourBall_mass32 (c0 : Pos d) (hc0 : ‖c0‖ = kap / 8) :
    (1 / 2) * (radDens d kap (kap / 8 + kap / 32) *
      volume.real (Metric.closedBall (0 : Pos d) (kap / 32))) <
      ∫ x in Metric.closedBall c0 (kap / 32), radDens d kap ‖x‖ := by
  have hk : kap = 1 / 16 := rfl
  set m := radDens d kap (kap / 8 + kap / 32)
  have hm : 0 < m := radDens_pos kap_pos (by rw [hk]; norm_num) (by rw [hk]; norm_num)
  have hV : volume.real (Metric.closedBall c0 (kap / 32)) =
      volume.real (Metric.closedBall (0 : Pos d) (kap / 32)) := by
    simp only [measureReal_def, Measure.addHaar_closedBall_center]
  have hVpos : 0 < volume.real (Metric.closedBall (0 : Pos d) (kap / 32)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ (by rw [hk]; norm_num)).ne'
      measure_closedBall_lt_top.ne
  have hle : ∫ x in Metric.closedBall c0 (kap / 32), m ≤
      ∫ x in Metric.closedBall c0 (kap / 32), radDens d kap ‖x‖ := by
    refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
      ((continuous_radDens_norm kap).integrable_of_hasCompactSupport
        (hasCompactSupport_radDens_norm kap_pos.le)).integrableOn
      Metric.isClosed_closedBall.measurableSet fun x hx => ?_
    refine radDens_antitone (norm_nonneg x) ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have := norm_le_insert' x c0
    linarith [norm_sub_norm_le x c0]
  rw [setIntegral_const, hV, smul_eq_mul] at hle
  nlinarith

/-- The small pair witness: `pairBundle` with `ρ₄ := κ/32` and the matching four-ball constant `c₄`. -/
@[expose] def pairBundleSmall (d : ℕ) (hd : 2 ≤ d) (s : ℝ) : FailData d :=
  { pairBundle d hd s with
    ρ₄ := kap / 32
    c₄ := (1 / 2) * (radDens d kap (kap / 8 + kap / 32) *
      volume.real (Metric.closedBall (0 : Pos d) (kap / 32))) }

/-- Non-vacuity of `IsFailData` for `pairBundleSmall` on the pair range (all 19 clauses). -/
theorem isFailData_pairBundleSmall (hd : 2 ≤ d) {s : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) : IsFailData d s (pairBundleSmall d hd s) := by
  have hk : kap = 1 / 16 := rfl
  have hκ := kap_pos
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, -, a18, a19⟩ :=
    isFailData_pairBundle hd hs
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, ?_, a18, a19⟩
  intro hs0
  refine ⟨by show (0:ℝ) < kap / 32; positivity, by show (0:ℝ) < kap / 8; positivity,
    by show kap / 8 + kap / 32 < kap / 2; rw [hk]; norm_num, ?_, fun hd'' j hj σ hσ => ?_⟩
  · show 0 < (1 / 2) * (radDens d kap (kap / 8 + kap / 32) *
      volume.real (Metric.closedBall (0 : Pos d) (kap / 32)))
    have hm : 0 < radDens d kap (kap / 8 + kap / 32) :=
      radDens_pos hκ (by rw [hk]; norm_num) (by rw [hk]; norm_num)
    have hV : 0 < volume.real (Metric.closedBall (0 : Pos d) (kap / 32)) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ (by rw [hk]; norm_num)).ne'
        measure_closedBall_lt_top.ne
    positivity
  · refine fourBall_mass32 _ ?_
    have hsn : ‖(EuclideanSpace.single j (1 : ℝ) : Pos d)‖ = 1 := by simp
    rw [norm_smul, Real.norm_eq_abs, hsn, mul_one, abs_mul]
    rcases hσ with rfl | rfl <;>
      simp [pairBundleSmall, pairBundle, abs_of_pos (show (0:ℝ) < kap / 8 by positivity)]

/-- The strict smallness `2 ρ₄ < r` for the small witness (`κ/16 < κ/8`). -/
theorem pairBundleSmall_strict (hd : 2 ≤ d) (s : ℝ) :
    2 * (pairBundleSmall d hd s).ρ₄ < (pairBundleSmall d hd s).r := by
  show 2 * (kap / 32) < kap / 8
  have := kap_pos; linarith

/-- The pair-range witness for the th:failure provider: `IsFailData` together with `2 ρ₄ < r`. -/
theorem exists_isFailData_pairs_small (hd : 2 ≤ d) {s : ℝ}
    (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    ∃ δ : FailData d, IsFailData d s δ ∧ 2 * δ.ρ₄ < δ.r :=
  ⟨pairBundleSmall d hd s, isFailData_pairBundleSmall hd hs, pairBundleSmall_strict hd s⟩

end KineticRiesz.Impl.LaneG.Failure
