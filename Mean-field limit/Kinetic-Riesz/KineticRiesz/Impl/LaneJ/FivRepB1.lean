module

public import KineticRiesz.Impl.LaneD.FivRepDefs

/-!
# REP_SPLIT [B1]: choice of the unobserved pair `l` (lane J, th:failure (iv) Fiv5, node 5g)

The statement is a byte-for-byte copy, made by script, of the block tagged `[B1]` in
`Workers/D/shared/REP_SPLIT.lean.txt` (sha256 c74a0b96), turned into the theorem `B1_holds`.
It is pure plane geometry on `Pos d = EuclideanSpace ℝ (Fin d)`. It uses no definition of
`FivRepDefs`; that module is imported with the opens of REP_SPLIT, as the coordinator asked.
The smallness hypothesis `2 * ρ₄ < r` is part of the stated lemma (the four-ball smallness of
REP_SPLIT), and the proof uses it.

Proof idea. Put `δ = r p₀ / (4 (1 + p₀))`, so `δ ≤ r/4` and `δ (1 + p₀) = r p₀ / 4`. With
`u = ⟪e, w⟫`, the cap hypothesis gives `u ≥ (7/8) ‖w‖`. The balls about `± r e` are more than `r`
apart, so they cannot both contain a point within `δ` of `C₀`. If the ball about `-s r e` contains
such a point, then `|⟪C₀ - s r e, w⟫| > δ + ρ₄ ‖w‖`, which gives the slab condition on the ball about
`s r e`. A case split on these facts selects the sign `s`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneJ.FivRepB1

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
open KineticRiesz.Impl.LaneD.Fiv5

theorem B1_holds (d : ℕ) :
  ∀ r ρ₄ p₀ : ℝ, 0 < r → 0 < ρ₄ → 2 * ρ₄ < r → 0 < p₀ →
  ∃ δa : ℝ, 0 < δa ∧ ∀ e : Pos d, ‖e‖ = 1 → ∀ C₀ w : Pos d, ‖‖w‖⁻¹ • w - e‖ ≤ 1 / 2 → p₀ ≤ ‖w‖ →
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ Metric.closedBall ((s * r) • e) ρ₄,
      δa < ‖C₀ - x‖ ∧ δa < |inner ℝ (C₀ - x) w|
  := by
  intro r ρ₄ p₀ hr hρ hρr hp
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = r * p₀ / (4 * (1 + p₀)) := ⟨_, rfl⟩
  have h1p : (1 + p₀) ≠ 0 := ne_of_gt (by linarith)
  have hδ1 : δ * (1 + p₀) = r * p₀ / 4 := by
    rw [hδdef]
    field_simp
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact div_pos (mul_pos hr hp) (by linarith)
  have hδr : δ ≤ r / 4 := by nlinarith [hδ1, hr, hp, hδpos]
  have hδ4 : δ ≤ r * p₀ / 4 := by nlinarith [hδ1, mul_pos hδpos hp]
  refine ⟨δ, hδpos, ?_⟩
  intro e he C₀ w hcap hpw
  have hW : 0 < ‖w‖ := lt_of_lt_of_le hp hpw
  -- the cap gives ⟪e, w⟫ ≥ (7/8) ‖w‖
  have hu : 7 / 8 * ‖w‖ ≤ inner ℝ e w := by
    have hv : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hW), inv_mul_cancel₀ hW.ne']
    have h1 := norm_sub_sq_real (‖w‖⁻¹ • w) e
    have h2 : ‖‖w‖⁻¹ • w - e‖ ^ 2 ≤ (1 / 2) ^ 2 := by
      nlinarith [norm_nonneg (‖w‖⁻¹ • w - e)]
    have hc : inner ℝ w e = inner ℝ e w := real_inner_comm e w
    rw [h1, hv, he, real_inner_smul_left, hc] at h2
    have h3 : 7 / 8 ≤ ‖w‖⁻¹ * inner ℝ e w := by nlinarith [h2]
    have h4 : 7 / 8 * ‖w‖ ≤ ‖w‖⁻¹ * inner ℝ e w * ‖w‖ := mul_le_mul_of_nonneg_right h3 hW.le
    have h5 : ‖w‖⁻¹ * inner ℝ e w * ‖w‖ = inner ℝ e w := by
      rw [mul_comm (‖w‖⁻¹) (inner ℝ e w), mul_assoc, inv_mul_cancel₀ hW.ne', mul_one]
    linarith [h4, h5]
  have h7 : 7 / 4 * r * ‖w‖ ≤ 2 * r * inner ℝ e w := by
    nlinarith [mul_le_mul_of_nonneg_left hu hr.le]
  -- core inequalities, uniform in C₀ and w
  have hA1 : (3 / 4 * r - δ) * p₀ < (7 / 4 * r - δ - 2 * ρ₄) * ‖w‖ := by
    have hab : 3 / 4 * r - δ < 7 / 4 * r - δ - 2 * ρ₄ := by linarith
    calc (3 / 4 * r - δ) * p₀ < (7 / 4 * r - δ - 2 * ρ₄) * p₀ := mul_lt_mul_of_pos_right hab hp
      _ ≤ (7 / 4 * r - δ - 2 * ρ₄) * ‖w‖ := mul_le_mul_of_nonneg_left hpw (by linarith)
  have hB : δ ≤ (3 / 4 * r - δ) * p₀ := by nlinarith [hδ1, mul_pos hr hp]
  have hcore : δ + ρ₄ * ‖w‖ < 2 * r * inner ℝ e w - δ * ‖w‖ - ρ₄ * ‖w‖ := by
    nlinarith [h7, hA1, hB]
  have hC : (3 / 4 * r) * p₀ < (7 / 4 * r - 2 * ρ₄) * ‖w‖ := by
    have hab : 3 / 4 * r < 7 / 4 * r - 2 * ρ₄ := by linarith
    calc (3 / 4 * r) * p₀ < (7 / 4 * r - 2 * ρ₄) * p₀ := mul_lt_mul_of_pos_right hab hp
      _ ≤ (7 / 4 * r - 2 * ρ₄) * ‖w‖ := mul_le_mul_of_nonneg_left hpw (by linarith)
  have hcore2 : 2 * δ < 7 / 4 * r * ‖w‖ - 2 * ρ₄ * ‖w‖ := by
    nlinarith [hC, hδ4, mul_pos hr hp]
  -- slab: if |⟪C₀ - s r e, w⟫| > δ + ρ₄ ‖w‖, the ball about s r e avoids the slab
  have hslab : ∀ s : ℝ, δ + ρ₄ * ‖w‖ < |inner ℝ (C₀ - (s * r) • e) w| →
      ∀ x ∈ Metric.closedBall ((s * r) • e) ρ₄, δ < |inner ℝ (C₀ - x) w| := by
    intro s hs x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hy : |inner ℝ (x - (s * r) • e) w| ≤ ρ₄ * ‖w‖ :=
      le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hsplit : inner ℝ (C₀ - x) w
        = inner ℝ (C₀ - (s * r) • e) w - inner ℝ (x - (s * r) • e) w := by
      rw [← inner_sub_left, sub_sub_sub_cancel_right]
    rw [hsplit]
    linarith [abs_sub_abs_le_abs_sub (inner ℝ (C₀ - (s * r) • e) w) (inner ℝ (x - (s * r) • e) w)]
  -- the two balls about ± r e cannot both contain a point within δ of C₀
  have hdisj : (∃ x ∈ Metric.closedBall ((1 * r) • e) ρ₄, ‖C₀ - x‖ ≤ δ) →
      ∀ x' ∈ Metric.closedBall ((-1 * r) • e) ρ₄, δ < ‖C₀ - x'‖ := by
    rintro ⟨x, hx, hxd⟩ x' hx'
    by_contra hcon
    have hxd' : ‖C₀ - x'‖ ≤ δ := not_lt.mp hcon
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hx'
    have e1 : ‖(1 * r) • e - x‖ ≤ ρ₄ := by
      rw [norm_sub_rev]
      exact hx
    have e2 : ‖x - C₀‖ ≤ δ := by
      rw [norm_sub_rev]
      exact hxd
    have hAB : ‖(1 * r) • e - (-1 * r) • e‖ = 2 * r := by
      rw [show (1 * r) • e - (-1 * r) • e = (2 * r) • e by module, norm_smul, he,
        Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < 2 * r), mul_one]
    have t1 := norm_sub_le_norm_sub_add_norm_sub ((1 * r) • e) x ((-1 * r) • e)
    have t2 := norm_sub_le_norm_sub_add_norm_sub x C₀ ((-1 * r) • e)
    have t3 := norm_sub_le_norm_sub_add_norm_sub C₀ x' ((-1 * r) • e)
    linarith [t1, t2, t3, e1, e2, hxd', hx', hAB, hδr, hρr, hr]
  -- if a point of the ball about -s r e is within δ of C₀, then |⟪C₀ - s r e, w⟫| is large
  have hkey : ∀ s t : ℝ, (s = 1 ∨ s = -1) → t = -s →
      (∃ x ∈ Metric.closedBall ((t * r) • e) ρ₄, ‖C₀ - x‖ ≤ δ) →
      δ + ρ₄ * ‖w‖ < |inner ℝ (C₀ - (s * r) • e) w| := by
    intro s t hs ht hex
    obtain ⟨x₀, hx₀, hd⟩ := hex
    rw [Metric.mem_closedBall, dist_eq_norm] at hx₀
    have hsplit : C₀ - (s * r) • e = (C₀ - x₀) + (x₀ - (t * r) • e) + (-2 * s * r) • e := by
      rw [ht]
      module
    have hf : inner ℝ (C₀ - (s * r) • e) w
        = inner ℝ (C₀ - x₀) w + inner ℝ (x₀ - (t * r) • e) w + (-2 * s * r) * inner ℝ e w := by
      rw [hsplit, inner_add_left, inner_add_left, real_inner_smul_left]
    have ha : |inner ℝ (C₀ - x₀) w| ≤ δ * ‖w‖ :=
      le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    have hb : |inner ℝ (x₀ - (t * r) • e) w| ≤ ρ₄ * ‖w‖ :=
      le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right hx₀ (norm_nonneg _))
    have hpos : 0 < 2 * r * inner ℝ e w := mul_pos (mul_pos two_pos hr) (by linarith)
    have hcabs : |(-2 * s * r) * inner ℝ e w| = 2 * r * inner ℝ e w := by
      rcases hs with rfl | rfl
      · rw [show (-2 * (1:ℝ) * r) * inner ℝ e w = -(2 * r * inner ℝ e w) by ring, abs_neg,
          abs_of_pos hpos]
      · rw [show (-2 * (-1:ℝ) * r) * inner ℝ e w = 2 * r * inner ℝ e w by ring, abs_of_pos hpos]
    have htri : |(-2 * s * r) * inner ℝ e w| ≤
        |inner ℝ (C₀ - x₀) w + inner ℝ (x₀ - (t * r) • e) w + (-2 * s * r) * inner ℝ e w|
          + |inner ℝ (C₀ - x₀) w| + |inner ℝ (x₀ - (t * r) • e) w| := by
      have h := abs_add_three (inner ℝ (C₀ - x₀) w + inner ℝ (x₀ - (t * r) • e) w
        + (-2 * s * r) * inner ℝ e w) (-inner ℝ (C₀ - x₀) w) (-inner ℝ (x₀ - (t * r) • e) w)
      have h3 : inner ℝ (C₀ - x₀) w + inner ℝ (x₀ - (t * r) • e) w + (-2 * s * r) * inner ℝ e w
          + -inner ℝ (C₀ - x₀) w + -inner ℝ (x₀ - (t * r) • e) w
          = (-2 * s * r) * inner ℝ e w := by
        ring
      rw [h3, abs_neg, abs_neg] at h
      exact h
    rw [hf]
    linarith [hcore, ha, hb, hcabs, htri]
  -- case split on the ball about +r e
  by_cases h1 : ∃ x ∈ Metric.closedBall ((1 * r) • e) ρ₄, ‖C₀ - x‖ ≤ δ
  · exact ⟨-1, Or.inr rfl, fun x hx => ⟨hdisj h1 x hx,
      hslab (-1) (hkey (-1) 1 (Or.inr rfl) (by norm_num) h1) x hx⟩⟩
  · have hdist1 : ∀ x ∈ Metric.closedBall ((1 * r) • e) ρ₄, δ < ‖C₀ - x‖ :=
      fun x hx => not_le.mp (fun h => h1 ⟨x, hx, h⟩)
    by_cases hs1 : δ + ρ₄ * ‖w‖ < |inner ℝ (C₀ - (1 * r) • e) w|
    · exact ⟨1, Or.inl rfl, fun x hx => ⟨hdist1 x hx, hslab 1 hs1 x hx⟩⟩
    · have hdist_m : ∀ x ∈ Metric.closedBall ((-1 * r) • e) ρ₄, δ < ‖C₀ - x‖ :=
        fun x hx => not_le.mp (fun h => hs1 (hkey 1 (-1) (Or.inl rfl) (by norm_num) ⟨x, hx, h⟩))
      have hdiff : inner ℝ (C₀ - (-1 * r) • e) w - inner ℝ (C₀ - (1 * r) • e) w
          = 2 * r * inner ℝ e w := by
        rw [← inner_sub_left, show (C₀ - (-1 * r) • e) - (C₀ - (1 * r) • e) = (2 * r) • e by module,
          real_inner_smul_left]
      have hslab_m : δ + ρ₄ * ‖w‖ < |inner ℝ (C₀ - (-1 * r) • e) w| := by
        have hA1' := not_lt.mp hs1
        linarith [le_abs_self (inner ℝ (C₀ - (-1 * r) • e) w),
          neg_le_abs (inner ℝ (C₀ - (1 * r) • e) w), hdiff, h7, hcore2, hA1']
      exact ⟨-1, Or.inr rfl, fun x hx => ⟨hdist_m x hx, hslab (-1) hslab_m x hx⟩⟩

end KineticRiesz.Impl.LaneJ.FivRepB1

end
