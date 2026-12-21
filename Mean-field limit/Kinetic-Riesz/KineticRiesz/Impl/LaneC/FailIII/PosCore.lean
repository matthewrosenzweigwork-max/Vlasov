module

public import KineticRiesz.LaneG.FailureFcircGen

/-!
# th:failure (iii), node Fiii4 (part 4a): the positivity compact set of `f°` (pairs, `d ≥ 2`)

Source l.6372-6378: "All endpoint phases lie in a fixed compact subset of `{f° > 0}` at each stage
for large `N`. Indeed the support of the relative limiting velocity convolved with the interior
boost ball is contained in the positivity set, and the restricted displacements stay strictly
inside this ball."

* `pairUGood δ`: the velocities `±p n` with `π p > 0`, `|n| = 1`, `g n > 0` (points where the density
  of `U₋` is positive);
* `failF_pos_pair`: `f°(x, v) > 0` if `|x| < ρC`, `u ∈ closure (pairUGood δ)` and `|v - u| < ρP`;
* `exists_failF_lower_pair`: for `r₁ < ρC`, `0 ≤ r₂ < ρP`, one `b > 0` bounds `f°` below on
  `{|x| ≤ r₁} × {v : ∃ u ∈ closure (pairUGood δ), |v - u| ≤ r₂}` (compactness and continuity).

Author C (sub-chain (iii)), reviewer B. Unconditional (numerical admissibility `IsFailData` only).
Consumer: Fiii4 part 4b/4c (`fiii4_pos`), plan Workers/C/notes/FAIL_III_PLAN.txt.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.FailIII

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d : ℕ}

/-- Velocities `±p n` at which the density of `U₋` is positive. -/
@[expose] def pairUGood (δ : FailData d) : Set (Pos d) :=
  {u | ∃ p : ℝ, ∃ n : Pos d, 0 < p ∧ 0 < δ.π p ∧ ‖n‖ = 1 ∧ 0 < δ.g n ∧ (u = p • n ∨ u = -(p • n))}

theorem norm_of_mem_pairUGood {δ : FailData d} {u : Pos d} (hu : u ∈ pairUGood δ) :
    ∃ p : ℝ, 0 < p ∧ 0 < δ.π p ∧ ‖u‖ = p := by
  obtain ⟨p, n, hp, hπ, hn, -, h⟩ := hu
  refine ⟨p, hp, hπ, ?_⟩
  rcases h with rfl | rfl <;> simp [norm_smul, hn, abs_of_pos hp]

theorem pairVelDens_pos {δ : FailData d} (hπ0 : ∀ r, 0 ≤ δ.π r) (hg0 : ∀ x, 0 ≤ δ.g x)
    {u : Pos d} (hu : u ∈ pairUGood δ) : 0 < pairVelDens δ.π δ.g u := by
  obtain ⟨p, n, hp, hπ, hn, hg, h⟩ := hu
  have hnorm : ‖u‖ = p := by rcases h with rfl | rfl <;> simp [norm_smul, hn, abs_of_pos hp]
  have hpow : 0 < p ^ (1 - (d : ℝ)) := Real.rpow_pos_of_pos hp _
  unfold pairVelDens
  rw [hnorm]
  refine div_pos (mul_pos ?_ hpow) two_pos
  rcases h with rfl | rfl
  · have hdir : p⁻¹ • (p • n) = n := by rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    rw [hdir]
    exact add_pos_of_pos_of_nonneg (mul_pos hπ hg) (mul_nonneg (hπ0 _) (hg0 _))
  · have hdir : p⁻¹ • -(-(p • n)) = n := by
      rw [neg_neg, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    rw [hdir]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hπ0 _) (hg0 _)) (mul_pos hπ hg)

theorem continuousAt_pairVelDens {π : ℝ → ℝ} {g : Pos d → ℝ} (hπ : Continuous π)
    (hg : Continuous g) {u : Pos d} (hu : u ≠ 0) : ContinuousAt (pairVelDens π g) u := by
  have hn0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hnorm : ContinuousAt (fun w : Pos d => ‖w‖) u := continuous_norm.continuousAt
  have hinv : ContinuousAt (fun w : Pos d => ‖w‖⁻¹) u := hnorm.inv₀ hn0
  have hpow : ContinuousAt (fun w : Pos d => ‖w‖ ^ (1 - (d : ℝ))) u := hnorm.rpow_const (Or.inl hn0)
  have hπn : ContinuousAt (fun w : Pos d => π ‖w‖) u := hπ.continuousAt.comp hnorm
  have hg1 : ContinuousAt (fun w : Pos d => g (‖w‖⁻¹ • w)) u :=
    hg.continuousAt.comp (hinv.smul continuousAt_id)
  have hg2 : ContinuousAt (fun w : Pos d => g (‖w‖⁻¹ • -w)) u :=
    hg.continuousAt.comp (hinv.smul continuousAt_id.neg)
  unfold pairVelDens
  exact (((hπn.mul hg1).add (hπn.mul hg2)).mul hpow).div_const 2

/-- Pointwise positivity of `f°` near the support of `law(C, P + U₋)` (l.6374-6377). -/
theorem failF_pos_pair (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ)
    {x v u : Pos d} (hx : ‖x‖ < δ.ρC) (hu : u ∈ closure (pairUGood δ)) (hv : ‖v - u‖ < δ.ρP) :
    0 < failF δ s (x, v) := by
  obtain ⟨-, -, -, hrPs, hrCpos, -, hrPpos, hrP0, -, -, hpair, -⟩ := hδ
  obtain ⟨hπd, hπ0, -, hπcs, -, -, -, -, -, ε, hcap⟩ := hpair hd
  have hgc : Continuous δ.g := hcap.2.2.2.1.continuous
  have hg0 : ∀ x, 0 ≤ δ.g x := hcap.2.2.2.2.1
  have hπc : Continuous δ.π := hπd.continuous
  have hrPc : Continuous fun w : Pos d => δ.rP ‖w‖ := hrPs.continuous
  -- a good velocity inside the open ball `B(v, ρP)`
  obtain ⟨u₀, hu₀b, hu₀⟩ := mem_closure_iff.1 hu (ball v δ.ρP) isOpen_ball
    (by rw [mem_ball, dist_comm, dist_eq_norm]; exact hv)
  have hu₀0 : u₀ ≠ 0 := by
    obtain ⟨p, hp, -, hn⟩ := norm_of_mem_pairUGood hu₀
    intro h; rw [h, norm_zero] at hn; linarith
  set F : Pos d → ℝ := fun w => δ.rP ‖v - w‖ * pairVelDens δ.π δ.g w with hF
  have hFc : ContinuousAt F u₀ :=
    ((hrPc.comp (continuous_const.sub continuous_id)).continuousAt).mul
      (continuousAt_pairVelDens hπc hgc hu₀0)
  have hFpos : 0 < F u₀ := by
    refine mul_pos (hrPpos _ ?_) (pairVelDens_pos hπ0 hg0 hu₀)
    rw [mem_ball, dist_comm, dist_eq_norm] at hu₀b
    exact hu₀b
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hFc.eventually (lt_mem_nhds hFpos))
  -- integrability: bounded continuous factor times the integrable density of `U₋`
  have hπi : Integrable δ.π := hπc.integrable_of_hasCompactSupport hπcs
  have hvi : Integrable (pairVelDens δ.π δ.g) :=
    integrable_pairVelDens (by omega) hπc.measurable hπ0 hg0 hπi hgc
  have hrPcs : HasCompactSupport fun w : Pos d => δ.rP ‖w‖ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) δ.ρP) fun w hw => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hw
    exact hrP0 w hw.le
  obtain ⟨B, hB⟩ := hrPcs.exists_bound_of_continuous hrPc
  have hFi : Integrable F := by
    refine hvi.bdd_mul (c := B)
      ((hrPc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun w => hB (v - w))
  have hF0 : 0 ≤ F := fun w =>
    mul_nonneg (by
      by_cases h : ‖v - w‖ < δ.ρP
      · exact (hrPpos _ h).le
      · rw [hrP0 _ (not_lt.1 h)]) (pairVelDens_nonneg hπ0 hg0 w)
  have hint : 0 < ∫ w, F w := by
    rw [integral_pos_iff_support_of_nonneg hF0 hFi]
    refine lt_of_lt_of_le (measure_ball_pos volume u₀ hη) (measure_mono fun w hw => ?_)
    exact (hball w hw).ne'
  rw [failF_of_two_le δ s hd]
  exact mul_pos (hrCpos x hx) hint

theorem isCompact_closure_pairUGood (hd : 2 ≤ d) {s : ℝ} {δ : FailData d}
    (hδ : IsFailData d s δ) : IsCompact (closure (pairUGood δ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpair, -⟩ := hδ
  obtain ⟨-, -, -, hπcs, -⟩ := hpair hd
  obtain ⟨R, hR⟩ := hπcs.isCompact.isBounded.subset_closedBall 0
  refine isCompact_of_isClosed_isBounded isClosed_closure
    ((isBounded_closedBall (x := (0 : Pos d)) (r := R)).subset ?_)
  refine closure_minimal (fun u hu => ?_) isClosed_closedBall
  obtain ⟨p, -, hπ, hn⟩ := norm_of_mem_pairUGood hu
  have hp := hR (subset_tsupport _ (Function.mem_support.2 hπ.ne'))
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hp
  rw [mem_closedBall, dist_zero_right, hn]
  exact (le_abs_self p).trans hp

/-- The positivity compact set (l.6372-6378): a uniform lower bound for `f°` on
`{|x| ≤ r₁} × {v : |v - u| ≤ r₂, u ∈ closure (pairUGood δ)}` when `r₁ < ρC`, `r₂ < ρP`. -/
theorem exists_failF_lower_pair (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ)
    {r₁ r₂ : ℝ} (h₁ : r₁ < δ.ρC) (h₂0 : 0 ≤ r₂) (h₂ : r₂ < δ.ρP) :
    ∃ b : ℝ, 0 < b ∧ ∀ x v u : Pos d, ‖x‖ ≤ r₁ → u ∈ closure (pairUGood δ) → ‖v - u‖ ≤ r₂ →
      b ≤ failF δ s (x, v) := by
  have hKU := isCompact_closure_pairUGood hd hδ
  set K : Set (Phase d) := closedBall (0 : Pos d) r₁ ×ˢ cthickening r₂ (closure (pairUGood δ))
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hKU.cthickening
  have hcont : Continuous (failF δ s) := (isCcProbDensity_failF hd hδ).1.continuous
  have hmem : ∀ x v u : Pos d, ‖x‖ ≤ r₁ → u ∈ closure (pairUGood δ) → ‖v - u‖ ≤ r₂ →
      ((x, v) : Phase d) ∈ K := fun x v u hx hu hv =>
    ⟨by rw [mem_closedBall, dist_zero_right]; exact hx,
      mem_cthickening_of_dist_le v u r₂ _ hu (by rw [dist_eq_norm]; exact hv)⟩
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun x v u hx hu hv => ?_⟩
    have := hmem x v u hx hu hv
    rw [hKe] at this
    exact absurd this (notMem_empty _)
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
  refine ⟨failF δ s z₀, ?_, fun x v u hx hu hv => hmin (hmem x v u hx hu hv)⟩
  obtain ⟨hz1, hz2⟩ := hz₀
  rw [hKU.cthickening_eq_biUnion_closedBall h₂0] at hz2
  obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 hz2
  rw [mem_closedBall, dist_eq_norm] at hzu
  rw [mem_closedBall, dist_zero_right] at hz1
  exact failF_pos_pair hd hδ (lt_of_le_of_lt hz1 h₁) hu (lt_of_le_of_lt hzu h₂)

end KineticRiesz.Impl.LaneC.FailIII
