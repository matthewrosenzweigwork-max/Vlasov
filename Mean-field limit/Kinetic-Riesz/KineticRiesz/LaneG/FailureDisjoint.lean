module

public import KineticRiesz.LaneG.FailureFcirc

/-!
# th:failure, F20-main (a): `S`-disjointness of the support of `f°` (pairs, `d ≥ 2`)

Source l.6146-6150. For admissible data (`IsFailData`, `2 ≤ d`), every point of `tsupport (failF δ s)`
has `x + v = C + P + u` with `‖C‖ ≤ ρC`, `‖P‖ ≤ ρP`, `u ∈ failUSupport δ s`; the disjointness clause
of `IsFailData` then gives the hypothesis `hdisj` of F19c. The support set is closed because the set
of admissible `u` is compact (`tsupport π` compact, unit sphere compact).

Proof-internal helper; unconditional. The triple case (`d = 1`) needs continuity of the limiting
velocities from sub-chain (i) and is not treated here.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
open scoped ENNReal Pointwise

variable {d : ℕ}

/-- Unit-direction set of admissible `p n` (one sign). -/
@[expose] def failUPlus (δ : FailData d) : Set (Pos d) :=
  (fun q : ℝ × Pos d => q.1 • q.2) '' (tsupport δ.π ×ˢ (Metric.sphere (0 : Pos d) 1 ∩ tsupport δ.g))

theorem isCompact_failUPlus (δ : FailData d) (hπ : HasCompactSupport δ.π) :
    IsCompact (failUPlus δ) :=
  (hπ.isCompact.prod ((isCompact_sphere _ _).inter_right (isClosed_tsupport _))).image
    (continuous_fst.smul continuous_snd)

/-- The closed set containing the support of `failF` (pairs). -/
@[expose] def failSuppSet (δ : FailData d) : Set (Phase d) :=
  Metric.closedBall (0 : Pos d) δ.ρC ×ˢ
    (Metric.closedBall (0 : Pos d) δ.ρP + (failUPlus δ ∪ -failUPlus δ))

theorem isClosed_failSuppSet (δ : FailData d) (hπ : HasCompactSupport δ.π) :
    IsClosed (failSuppSet δ) := by
  refine Metric.isClosed_closedBall.prod ?_
  exact ((isCompact_closedBall _ _).add ((isCompact_failUPlus δ hπ).union
    (isCompact_failUPlus δ hπ).neg)).isClosed

/-- A nonzero value of `pairVelDens` comes from an admissible `±p n`. -/
theorem mem_failUPlus_of_pairVelDens_ne {δ : FailData d} {u : Pos d}
    (hπ0 : tsupport δ.π ⊆ Ioi 0) (hu : pairVelDens δ.π δ.g u ≠ 0) :
    u ∈ failUPlus δ ∪ -failUPlus δ := by
  unfold pairVelDens at hu
  have hπu : δ.π ‖u‖ ≠ 0 := by
    intro h; apply hu; simp [h]
  have hpt : ‖u‖ ∈ tsupport δ.π := subset_tsupport _ hπu
  have hu0 : u ≠ 0 := by
    intro h; have := hπ0 hpt; simp [h] at this
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  by_cases hg : δ.g (‖u‖⁻¹ • u) ≠ 0
  · left
    refine ⟨(‖u‖, ‖u‖⁻¹ • u), ⟨hpt, ?_, subset_tsupport _ hg⟩, ?_⟩
    · simp [norm_smul, hn]
    · simp [smul_smul, mul_inv_cancel₀ hn]
  · push Not at hg
    have hg' : δ.g (‖u‖⁻¹ • -u) ≠ 0 := by
      intro h; apply hu; rw [hg, h]; ring
    right
    refine ⟨(‖u‖, ‖u‖⁻¹ • -u), ⟨hpt, ?_, subset_tsupport _ hg'⟩, ?_⟩
    · simp [norm_smul, hn]
    · simp [smul_smul, mul_inv_cancel₀ hn]

theorem support_failF_subset (hd : 2 ≤ d) {δ : FailData d} {s : ℝ}
    (hρC : ∀ x : Pos d, δ.ρC ≤ ‖x‖ → δ.rC ‖x‖ = 0) (hρP : ∀ v : Pos d, δ.ρP ≤ ‖v‖ → δ.rP ‖v‖ = 0)
    (hπ0 : tsupport δ.π ⊆ Ioi 0) :
    Function.support (failF δ s) ⊆ failSuppSet δ := by
  intro z hz
  rw [Function.mem_support, failF_of_two_le _ _ hd] at hz
  unfold fcircDens at hz
  have hC : δ.rC ‖z.1‖ ≠ 0 := left_ne_zero_of_mul hz
  have hI : (∫ u, δ.rP ‖z.2 - u‖ * pairVelDens δ.π δ.g u) ≠ 0 := right_ne_zero_of_mul hz
  have hex : ∃ u, δ.rP ‖z.2 - u‖ * pairVelDens δ.π δ.g u ≠ 0 := by
    by_contra h
    push Not at h
    exact hI (by simp [h])
  obtain ⟨u, hu⟩ := hex
  refine ⟨?_, z.2 - u, ?_, u, mem_failUPlus_of_pairVelDens_ne hπ0 (right_ne_zero_of_mul hu), ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h; exact hC (hρC _ (le_of_lt (not_le.1 h)))
  · rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h; exact left_ne_zero_of_mul hu (hρP _ (le_of_lt (not_le.1 h)))
  · simp

theorem tsupport_failF_subset (hd : 2 ≤ d) {δ : FailData d} {s : ℝ}
    (hρC : ∀ x : Pos d, δ.ρC ≤ ‖x‖ → δ.rC ‖x‖ = 0) (hρP : ∀ v : Pos d, δ.ρP ≤ ‖v‖ → δ.rP ‖v‖ = 0)
    (hπ : HasCompactSupport δ.π) (hπ0 : tsupport δ.π ⊆ Ioi 0) :
    tsupport (failF δ s) ⊆ failSuppSet δ :=
  closure_minimal (support_failF_subset hd hρC hρP hπ0) (isClosed_failSuppSet δ hπ)

theorem failUPlus_subset (hd : 2 ≤ d) (δ : FailData d) (s : ℝ) :
    failUPlus δ ∪ -failUPlus δ ⊆ failUSupport δ s := by
  intro u hu
  simp only [failUSupport, hd, ite_true]
  rcases hu with ⟨q, ⟨hp, hn1, hng⟩, rfl⟩ | ⟨q, ⟨hp, hn1, hng⟩, hq⟩
  · exact ⟨q.1, hp, q.2, by simpa using hn1, hng, Or.inl rfl⟩
  · refine ⟨q.1, hp, q.2, by simpa using hn1, hng, Or.inr ?_⟩
    simp only at hq
    rw [hq, neg_neg]

/-- F20-main (a): the hypothesis `hdisj` of F19c for `fc = failF δ s`, `2 ≤ d`. -/
theorem failF_hdisj (hd : 2 ≤ d) {s : ℝ} {δ : FailData d} (hδ : IsFailData d s δ) :
    ∀ z ∈ tsupport (failF δ s), ∀ z' ∈ tsupport (failF δ s),
      z.1 + z.2 ≠ srcS d (z'.1 + z'.2) := by
  obtain ⟨-, -, -, -, -, hρC, -, hρP, -, -, hpair, -, hdisj, -⟩ := hδ
  obtain ⟨-, -, -, hπs, hπ0, -⟩ := hpair hd
  intro z hz z' hz'
  obtain ⟨hz1, P, hP, u, hu, hz2⟩ := tsupport_failF_subset hd hρC hρP hπs hπ0 hz
  obtain ⟨hz1', P', hP', u', hu', hz2'⟩ := tsupport_failF_subset hd hρC hρP hπs hπ0 hz'
  rw [Metric.mem_closedBall, dist_zero_right] at hz1 hz1' hP hP'
  have e : z.1 + z.2 = z.1 + P + u := by rw [← hz2]; abel_nf
  have e' : z'.1 + z'.2 = z'.1 + P' + u' := by rw [← hz2']; abel_nf
  rw [e, e']
  exact hdisj _ _ _ _ u (failUPlus_subset hd δ s hu) u' (failUPlus_subset hd δ s hu')
    hz1 hz1' hP hP'

end KineticRiesz.Impl.LaneG.Failure
