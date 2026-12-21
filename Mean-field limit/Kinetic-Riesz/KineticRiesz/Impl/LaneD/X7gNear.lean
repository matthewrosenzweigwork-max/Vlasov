module

public import KineticRiesz.Impl.LaneD.X7gGrp
public import KineticRiesz.Impl.LaneD.X7gCut

/-!
# X7g node GP.4c, sub-step c4: the near part (source l.8833-8838)

`∫_I ∫_group 1_{|Y|<R} |Y|^{-1-s} dF_{inf I} dt ≤ C Δ D_W ∫_0^R r^{d-2-s} dr`. With the dual GP.1s/eq:densityP bound
(X7gGrp) and `φ = 1_{B(X_t z₀, R)} |· - X_t z₀|^{-1-s}`, the spatial integral is `∫_{B(0,R)} |K_s| = R^{d-1-s} ∫_{B(0,1)} |K_s|`
(exact scaling), finite for `s + 1 < d`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- Homogeneity of the force kernel: `|K_s(R u)| = R^{-(s+1)} |K_s(u)|` for `R > 0`. -/
theorem enorm_rieszForce_smul {s R : ℝ} (hR : 0 < R) (u : Pos d) :
    ‖rieszForce s (R • u)‖ₑ = ENNReal.ofReal (R ^ (-(s + 1))) * ‖rieszForce s u‖ₑ := by
  by_cases hu : u = 0
  · subst hu
    simp [rieszForce]
  · have hRu : R • u ≠ 0 := smul_ne_zero hR.ne' hu
    rw [← ofReal_norm, ← ofReal_norm, norm_rieszForce_eq hRu, norm_rieszForce_eq hu,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), norm_smul, Real.norm_of_nonneg hR.le,
      Real.mul_rpow hR.le (norm_nonneg u)]

/-- **Exact scaling of the small-ball kernel integral (l.8838, `∫_0^R r^{d-2-s} dr ∝ R^{d-1-s}`).** -/
theorem lintegral_ball_rieszForce {s R : ℝ} (hR : 0 < R) :
    ∫⁻ y in ball (0 : Pos d) R, ‖rieszForce s y‖ₑ =
      ENNReal.ofReal (R ^ ((d : ℝ) - 1 - s)) * ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ := by
  have hK : Measurable (rieszForce (d := d) s) := by
    unfold rieszForce
    exact (measurable_norm.pow_const _).inv.smul measurable_id
  set F : Pos d → ℝ≥0∞ := fun y => ‖rieszForce s y‖ₑ with hF
  have hFm : Measurable F := hK.enorm
  set g : Pos d → ℝ≥0∞ := (ball (0 : Pos d) R).indicator F with hg
  have hgm : Measurable g := hFm.indicator measurableSet_ball
  have hmap := Measure.map_addHaar_smul (volume : Measure (Pos d)) hR.ne'
  rw [finrank_euclideanSpace_fin] at hmap
  have key : ∫⁻ u, g (R • u) = ENNReal.ofReal (|(R ^ d)⁻¹|) * ∫⁻ y, g y := by
    rw [← lintegral_map hgm (measurable_const_smul R), hmap, lintegral_smul_measure, smul_eq_mul]
  have hpt : ∀ u : Pos d, g (R • u) =
      ENNReal.ofReal (R ^ (-(s + 1))) * (ball (0 : Pos d) 1).indicator F u := fun u => by
    have hmem : R • u ∈ ball (0 : Pos d) R ↔ u ∈ ball (0 : Pos d) 1 := by
      simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le]
      constructor
      · intro h; nlinarith [norm_nonneg u]
      · intro h; nlinarith [norm_nonneg u]
    by_cases hu : u ∈ ball (0 : Pos d) 1
    · rw [hg, indicator_of_mem (hmem.2 hu), indicator_of_mem hu, hF]
      exact enorm_rieszForce_smul hR u
    · rw [hg, indicator_of_notMem (fun h => hu (hmem.1 h)), indicator_of_notMem hu, mul_zero]
  have hRd : 0 < R ^ d := pow_pos hR d
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  change ∫⁻ y, g y = _
  have hinv : ENNReal.ofReal (R ^ d) * ENNReal.ofReal (|(R ^ d)⁻¹|) = 1 := by
    rw [abs_of_pos (inv_pos.2 hRd), ← ENNReal.ofReal_mul hRd.le, mul_inv_cancel₀ hRd.ne',
      ENNReal.ofReal_one]
  calc ∫⁻ y, g y = ENNReal.ofReal (R ^ d) * ∫⁻ u, g (R • u) := by
        rw [key, ← mul_assoc, hinv, one_mul]
    _ = ENNReal.ofReal (R ^ d) * (ENNReal.ofReal (R ^ (-(s + 1))) *
          ∫⁻ u, (ball (0 : Pos d) 1).indicator F u) := by
        rw [lintegral_congr hpt, lintegral_const_mul _ (hFm.indicator measurableSet_ball)]
    _ = ENNReal.ofReal (R ^ ((d : ℝ) - 1 - s)) * ∫⁻ u, (ball (0 : Pos d) 1).indicator F u := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hRd.le, ← Real.rpow_natCast,
          ← Real.rpow_add hR]
        congr 3
        ring

/-- The unit-ball kernel integral is finite for `0 ≤ s`, `s + 1 < d`. -/
theorem lintegral_unitBall_rieszForce_lt_top {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) :
    ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ < ⊤ := by
  have hd : 1 ≤ d := LaneE.SingIBP.one_le_d_of hs0 hsd
  have hi : IntegrableOn (rieszForce (d := d) s) (closedBall 0 1) :=
    (LaneA.locallyIntegrable_rieszForce hd hs0 hsd).integrableOn_isCompact (isCompact_closedBall 0 1)
  exact (hi.mono_set ball_subset_closedBall).2

/-- **GP.4c c4 at one time (l.8833-8838).** -/
theorem near_part_le (hd : 1 ≤ d) {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {M₀ : ℝ} (hM₀ : ∀ z, f₀ z ≤ M₀) {a₁ Δ : ℝ}
    (hI : Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) b)
    (hstop : ∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1)
    {A : ℝ} (hA : ∀ z, ‖(Φ a₁ z).2 - z.2‖ ≤ A - 2)
    {W : ℝ} (hW : 1 ≤ W) {v : Pos d} {G : Set (Phase d)}
    (hGW : ∀ z ∈ G, min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - v‖ < 2 * W)
    {t : ℝ} (ht : t ∈ Icc a₁ (a₁ + Δ)) (z₀ : Phase d) {R : ℝ} (hR : 0 < R) :
    ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
        (ball (Φ t z₀).1 R).indicator (fun x => ‖rieszForce s (x - (Φ t z₀).1)‖ₑ) (Φ t z).1 ≤
      ENNReal.ofReal (2 * (3 * Real.sqrt d) ^ d) * volume (ball (0 : Pos d) 1) *
        (ENNReal.ofReal M₀ + slabSum f₀) * ENNReal.ofReal (min W A ^ d) *
        (ENNReal.ofReal (R ^ ((d : ℝ) - 1 - s)) * ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ) := by
  have hK : Measurable (rieszForce (d := d) s) := by
    unfold rieszForce
    exact (measurable_norm.pow_const _).inv.smul measurable_id
  have hφ : Measurable ((ball (Φ t z₀).1 R).indicator
      (fun x => ‖rieszForce s (x - (Φ t z₀).1)‖ₑ)) :=
    ((hK.comp (measurable_id.sub measurable_const)).enorm).indicator isOpen_ball.measurableSet
  refine (group_lintegral_le_min hd hs hb hf hΦ hM₀ hI hstop hA hW hGW ht _ hφ).trans_eq ?_
  rw [← lintegral_ball_rieszForce hR]
  congr 1
  rw [← lintegral_indicator (s := ball (0 : Pos d) R) isOpen_ball.measurableSet,
    ← lintegral_add_right_eq_self _ (Φ t z₀).1]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ ball (0 : Pos d) R
  · have hy' : y + (Φ t z₀).1 ∈ ball (Φ t z₀).1 R := by
      simpa [mem_ball, dist_eq_norm] using hy
    rw [indicator_of_mem hy', indicator_of_mem hy, add_sub_cancel_right]
  · have hy' : y + (Φ t z₀).1 ∉ ball (Φ t z₀).1 R := by
      simpa [mem_ball, dist_eq_norm] using hy
    rw [indicator_of_notMem hy', indicator_of_notMem hy]

/-- **GP.4c c4, time-integrated (l.8833-8838):** `≤ Δ · C D_W R^{d-1-s}`. -/
theorem near_part_time_le (hd : 1 ≤ d) {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {M₀ : ℝ} (hM₀ : ∀ z, f₀ z ≤ M₀) {a₁ Δ : ℝ}
    (hI : Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) b)
    (hstop : ∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1)
    {A : ℝ} (hA : ∀ z, ‖(Φ a₁ z).2 - z.2‖ ≤ A - 2)
    {W : ℝ} (hW : 1 ≤ W) {v : Pos d} {G : Set (Phase d)}
    (hGW : ∀ z ∈ G, min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - v‖ < 2 * W) (z₀ : Phase d) {R : ℝ} (hR : 0 < R) :
    ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
        (ball (Φ t z₀).1 R).indicator (fun x => ‖rieszForce s (x - (Φ t z₀).1)‖ₑ) (Φ t z).1 ≤
      ENNReal.ofReal (2 * (3 * Real.sqrt d) ^ d) * volume (ball (0 : Pos d) 1) *
        (ENNReal.ofReal M₀ + slabSum f₀) * ENNReal.ofReal (min W A ^ d) *
        (ENNReal.ofReal (R ^ ((d : ℝ) - 1 - s)) * ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ) *
        ENNReal.ofReal Δ := by
  refine (setLIntegral_mono measurable_const fun t ht =>
    near_part_le hd hs hb hf hΦ hM₀ hI hstop hA hW hGW ht z₀ hR).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left]

end KineticRiesz.Impl.LaneD.X7g
