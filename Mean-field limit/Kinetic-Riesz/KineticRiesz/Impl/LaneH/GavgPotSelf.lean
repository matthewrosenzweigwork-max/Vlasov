module

public import KineticRiesz.Impl.LaneH.GavgMeas
public import KineticRiesz.Frozen.Shared.interactionPos
public import KineticRiesz.Impl.LaneH.GavgEnergyG
public import KineticRiesz.Impl.LaneH.GavgMean

/-! # Lane H checked helpers: lem:gavg chain, node G10 (potential energy), self terms
Author: worker-H (Claude Opus 5.5), 2026-12-14. Checked-helper candidates, not anchors.
Source l.7884-7903: the equal-index contribution is `ℓ^{-s} L^{-2} Σ_j I(ρ_j) ≈ I(ρ_{G_u})` with `ℓ^{-s} = L`,
and `‖g_s * ρ_{G_u}‖_∞ ≤ C(1+A)^{-s}` by the decay of lem:packet.
* `nearR`, `lintegral_nearR`, `riesz_le_nearR`, `conv_bound`: `∫ g_s(x-y) ρ(y) dy ≤ (1/s)(M r^{d-s} N + r^{-s} m)`
  for `ρ ≤ M`, `∫ ρ ≤ m`;
* `lintegral_smul_eq`: Lebesgue scaling. -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open Set MeasureTheory Filter
open scoped ENNReal NNReal
open KineticRiesz

variable {d : ℕ}

/-- The truncated kernel `|z|^{-s} 1{|z| ≤ r}`. -/
@[expose] noncomputable def nearR (s r : ℝ) (z : Pos d) : ℝ := if ‖z‖ ≤ r then ‖z‖ ^ (-s) else 0

theorem nearR_nonneg (s r : ℝ) (z : Pos d) : 0 ≤ nearR s r z := by
  unfold nearR; split_ifs <;> positivity

theorem measurable_nearR (s r : ℝ) : Measurable (nearR (d := d) s r) := by
  unfold nearR
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (measurable_norm.pow_const _) measurable_const

theorem lintegral_smul_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (φ : Pos d → ℝ≥0∞) :
    ∫⁻ y, φ y = ENNReal.ofReal (ℓ ^ d) * ∫⁻ Y, φ (ℓ • Y) := by
  have h := lintegral_scaled_shift (d := d) hℓ 0 (fun y => φ (-y))
  simp only [zero_sub, neg_neg] at h
  rw [← h]
  exact (lintegral_neg_eq_self φ).symm

theorem nearR_smul {s r : ℝ} (hr : 0 < r) (w : Pos d) :
    nearR s r (r • w) = r ^ (-s) * KineticRiesz.LaneA.nearOne (s - 1) w := by
  unfold nearR KineticRiesz.LaneA.nearOne
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have e : -(s - 1 + 1) = -s := by ring
  by_cases hw : ‖w‖ ≤ 1
  · have : r * ‖w‖ ≤ r := by nlinarith [norm_nonneg w]
    rw [if_pos this, if_pos hw, e, Real.mul_rpow hr.le (norm_nonneg _)]
  · have : ¬ r * ‖w‖ ≤ r := by
      intro h; apply hw; nlinarith
    rw [if_neg this, if_neg hw, mul_zero]

theorem lintegral_nearR (hd : 1 ≤ d) {s : ℝ} (hsd : s < d) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z : Pos d, ENNReal.ofReal (nearR s r z) =
      ENNReal.ofReal (r ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) := by
  rw [lintegral_smul_eq hr]
  have hn := KineticRiesz.LaneA.lintegral_nearOne (d := d) hd (s := s - 1) (by linarith)
  have e : ∀ w : Pos d, ENNReal.ofReal (nearR s r (r • w)) =
      ENNReal.ofReal (r ^ (-s)) * ENNReal.ofReal (KineticRiesz.LaneA.nearOne (s - 1) w) := fun w => by
    rw [nearR_smul hr, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  simp_rw [e]
  rw [lintegral_const_mul _ (KineticRiesz.LaneA.measurable_nearOne _).ennreal_ofReal, hn,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hrd : r ^ d = r ^ (d : ℝ) := (Real.rpow_natCast r d).symm
  rw [hrd, ← Real.rpow_add hr]
  ring_nf

theorem riesz_le_nearR {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 < r) (z : Pos d) :
    rieszPotential s z ≤ (1 / s) * (nearR s r z + r ^ (-s)) := by
  simp only [rieszPotential, hs.ne', ite_false, nearR]
  rw [one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hs.le
  split_ifs with h
  · linarith [Real.rpow_nonneg hr.le (-s)]
  · have hz : r < ‖z‖ := not_le.1 h
    linarith [Real.rpow_le_rpow_of_nonpos hr hz.le (by linarith : -s ≤ 0)]

theorem conv_bound (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) {ρ : Pos d → ℝ≥0∞}
    (hρm : Measurable ρ) {M m : ℝ} (hM : ∀ y, ρ y ≤ ENNReal.ofReal M) (hm : ∫⁻ y, ρ y ≤ ENNReal.ofReal m)
    (hM0 : 0 ≤ M) (hm0 : 0 ≤ m) {r : ℝ} (hr : 0 < r) (x : Pos d) :
    ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y)) * ρ y ≤
      ENNReal.ofReal ((1 / s) * (M * (r ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) +
        r ^ (-s) * m)) := by
  have hN0 : 0 ≤ KineticRiesz.LaneA.nearConst d (s - 1) :=
    KineticRiesz.LaneA.nearConst_nonneg (by linarith)
  have hs1 : 0 ≤ 1 / s := by positivity
  have hrs : 0 ≤ r ^ (-s) := Real.rpow_nonneg hr.le _
  have hpt : ∀ y, ENNReal.ofReal (rieszPotential s (x - y)) * ρ y ≤
      ENNReal.ofReal (1 / s * M * nearR s r (x - y)) + ENNReal.ofReal (1 / s * r ^ (-s)) * ρ y := by
    intro y
    have hn0 := nearR_nonneg s r (x - y)
    calc ENNReal.ofReal (rieszPotential s (x - y)) * ρ y
        ≤ ENNReal.ofReal (1 / s * nearR s r (x - y) + 1 / s * r ^ (-s)) * ρ y := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have := riesz_le_nearR hs hr (x - y)
          linarith [mul_add (1 / s) (nearR s r (x - y)) (r ^ (-s))]
      _ = ENNReal.ofReal (1 / s * nearR s r (x - y)) * ρ y +
            ENNReal.ofReal (1 / s * r ^ (-s)) * ρ y := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
      _ ≤ _ := by
          gcongr
          calc ENNReal.ofReal (1 / s * nearR s r (x - y)) * ρ y
              ≤ ENNReal.ofReal (1 / s * nearR s r (x - y)) * ENNReal.ofReal M :=
                mul_le_mul' le_rfl (hM y)
            _ = ENNReal.ofReal (1 / s * M * nearR s r (x - y)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
  have hAm : Measurable fun y => ENNReal.ofReal (1 / s * M * nearR s r (x - y)) :=
    (measurable_const.mul ((measurable_nearR s r).comp (measurable_const.sub measurable_id))).ennreal_ofReal
  have hA : ∫⁻ y, ENNReal.ofReal (1 / s * M * nearR s r (x - y)) =
      ENNReal.ofReal (1 / s * M) *
        ENNReal.ofReal (r ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) := by
    have h1 : ∫⁻ y, ENNReal.ofReal (nearR s r (x - y)) =
        ENNReal.ofReal (r ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) := by
      have := lintegral_sub_left_eq_self (μ := (volume : Measure (Pos d)))
        (fun z => ENNReal.ofReal (nearR s r z)) x
      exact this.trans (lintegral_nearR hd hsd hr)
    have h2 : ∀ y, ENNReal.ofReal (1 / s * M * nearR s r (x - y)) =
        ENNReal.ofReal (1 / s * M) * ENNReal.ofReal (nearR s r (x - y)) := fun y =>
      ENNReal.ofReal_mul (by positivity)
    simp only [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1]
  calc ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y)) * ρ y
      ≤ ∫⁻ y, ENNReal.ofReal (1 / s * M * nearR s r (x - y)) +
          ENNReal.ofReal (1 / s * r ^ (-s)) * ρ y := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / s * M) *
          ENNReal.ofReal (r ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) +
          ENNReal.ofReal (1 / s * r ^ (-s)) * ∫⁻ y, ρ y := by
        rw [lintegral_add_left hAm, lintegral_const_mul _ hρm, hA]
    _ ≤ ENNReal.ofReal (1 / s * M) *
          ENNReal.ofReal (r ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) +
          ENNReal.ofReal (1 / s * r ^ (-s)) * ENNReal.ofReal m := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

theorem rieszPotential_smul_of_pos {s : ℝ} (hs : 0 < s) {ℓ : ℝ} (hℓ : 0 < ℓ) (z : Pos d) :
    rieszPotential s (ℓ • z) = ℓ ^ (-s) * rieszPotential s z := by
  simp only [rieszPotential, hs.ne', ite_false]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ, Real.mul_rpow hℓ.le (norm_nonneg _), mul_div_assoc]

/-- The scaled bump of one component: velocity profile of `G_u` plus the error layer. -/
@[expose] noncomputable def bumpH (Gu : Phase d → ℝ) (ε R : ℝ) (Y : Pos d) : ℝ≥0∞ :=
  ∫⁻ v, (ENNReal.ofReal (Gu (Y, v)) +
    (Metric.closedBall (0 : Phase d) R).indicator (fun _ => ENNReal.ofReal ε) (Y, v))

theorem measurable_bumpH {Gu : Phase d → ℝ} (hGm : Measurable Gu) (ε R : ℝ) :
    Measurable (bumpH Gu ε R) := by
  unfold bumpH
  exact Measurable.lintegral_prod_right' (f := fun q : Pos d × Pos d => ENNReal.ofReal (Gu q) +
    (Metric.closedBall (0 : Phase d) R).indicator (fun _ => ENNReal.ofReal ε) q)
    (hGm.ennreal_ofReal.add (measurable_const.indicator measurableSet_closedBall))

theorem bumpH_le {Gu : Phase d → ℝ} (hGm : Measurable Gu) {ε R M : ℝ}
    (hρG : ∀ y, ∫⁻ v, ENNReal.ofReal (Gu (y, v)) ≤ ENNReal.ofReal M) (hM0 : 0 ≤ M) (hε : 0 ≤ ε)
    (Y : Pos d) :
    bumpH Gu ε R Y ≤
      ENNReal.ofReal (M + ε * (volume (Metric.closedBall (0 : Pos d) R)).toReal) := by
  unfold bumpH
  have hfin : volume (Metric.closedBall (0 : Pos d) R) ≠ ⊤ :=
    (isCompact_closedBall (0 : Pos d) R).measure_lt_top.ne
  rw [lintegral_add_left (f := fun v => ENNReal.ofReal (Gu (Y, v)))
      ((hGm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal),
    ENNReal.ofReal_add hM0 (by positivity), ENNReal.ofReal_mul hε, ENNReal.ofReal_toReal hfin]
  refine add_le_add (hρG Y) ?_
  calc ∫⁻ v, (Metric.closedBall (0 : Phase d) R).indicator (fun _ => ENNReal.ofReal ε) (Y, v)
      ≤ ∫⁻ v, (Metric.closedBall (0 : Pos d) R).indicator (fun _ => ENNReal.ofReal ε) v := by
        refine lintegral_mono fun v => ?_
        by_cases hv : ((Y, v) : Phase d) ∈ Metric.closedBall (0 : Phase d) R
        · have : v ∈ Metric.closedBall (0 : Pos d) R := by
            rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
            exact (norm_snd_le ((Y, v) : Phase d)).trans hv
          rw [indicator_of_mem hv, indicator_of_mem this]
        · rw [indicator_of_notMem hv]; exact zero_le
    _ = _ := by rw [lintegral_indicator_const measurableSet_closedBall, mul_comm]

theorem lintegral_bumpH_le {Gu : Phase d → ℝ} (hGm : Measurable Gu) {ε R : ℝ} (hε : 0 ≤ ε)
    (hmass : ∫⁻ z, ENNReal.ofReal (Gu z) ≤ 1) :
    ∫⁻ Y, bumpH Gu ε R Y ≤
      ENNReal.ofReal (1 + ε * (volume (Metric.closedBall (0 : Phase d) R)).toReal) := by
  have hfin : volume (Metric.closedBall (0 : Phase d) R) ≠ ⊤ :=
    (isCompact_closedBall (0 : Phase d) R).measure_lt_top.ne
  have hm : Measurable fun q : Phase d => ENNReal.ofReal (Gu q) +
      (Metric.closedBall (0 : Phase d) R).indicator (fun _ => ENNReal.ofReal ε) q :=
    hGm.ennreal_ofReal.add (measurable_const.indicator measurableSet_closedBall)
  unfold bumpH
  rw [← lintegral_prod _ hm.aemeasurable]
  rw [show ((volume : Measure (Pos d)).prod volume) = (volume : Measure (Phase d)) from rfl,
    lintegral_add_left hGm.ennreal_ofReal, lintegral_indicator_const measurableSet_closedBall,
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul hε,
    ENNReal.ofReal_toReal hfin]
  exact add_le_add hmass le_rfl

theorem self_comp_bound (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {F : Phase d → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    {Gu : Phase d → ℝ} (hGm : Measurable Gu) (hG0 : ∀ z, 0 ≤ Gu z) {a p : Pos d} {ε R M : ℝ} (hε : 0 ≤ ε) (hM0 : 0 ≤ M)
    (hclose : ∀ y v : Pos d, ℓ ^ d * F (ℓ • y, v) ≤ Gu (y - a, v - p) + ε)
    (hsupp : ∀ y v : Pos d, F (ℓ • y, v) ≠ 0 → ‖((y - a, v - p) : Phase d)‖ ≤ R)
    (hρG : ∀ y, ∫⁻ v, ENNReal.ofReal (Gu (y, v)) ≤ ENNReal.ofReal M)
    (hmass : ∫⁻ z, ENNReal.ofReal (Gu z) ≤ 1) {r : ℝ} (hr : 0 < r) (x : Pos d) :
    ∫⁻ y, ENNReal.ofReal (rieszPotential s (x - y)) * spatialDensityL F y ≤
      ENNReal.ofReal (ℓ ^ (-s) * ((1 / s) *
        ((M + ε * (volume (Metric.closedBall (0 : Pos d) R)).toReal) *
          (r ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) +
        r ^ (-s) * (1 + ε * (volume (Metric.closedBall (0 : Phase d) R)).toReal)))) := by
  set h := bumpH Gu ε R
  -- step 1: the scaled spatial density is below the bump
  have hstep1 : ∀ Y, ENNReal.ofReal (ℓ ^ d) * spatialDensityL F (ℓ • Y) ≤ h (Y - a) := fun Y => by
    unfold spatialDensityL
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [h, bumpH]
    rw [← lintegral_sub_right_eq_self (μ := (volume : Measure (Pos d))) (fun v =>
      ENNReal.ofReal (Gu (Y - a, v)) +
        (Metric.closedBall (0 : Phase d) R).indicator (fun _ => ENNReal.ofReal ε) (Y - a, v)) p]
    refine lintegral_mono fun v => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    by_cases hF : F (ℓ • Y, v) = 0
    · rw [hF, mul_zero, ENNReal.ofReal_zero]; exact zero_le
    · have hb : ((Y - a, v - p) : Phase d) ∈ Metric.closedBall (0 : Phase d) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hsupp Y v hF
      rw [indicator_of_mem hb, ← ENNReal.ofReal_add (hG0 _) hε]
      exact ENNReal.ofReal_le_ofReal (hclose Y v)
  have hW : ∀ Y : Pos d, rieszPotential s (x - ℓ • Y) = ℓ ^ (-s) * rieszPotential s (ℓ⁻¹ • x - Y) :=
    fun Y => by
      rw [← rieszPotential_smul_of_pos hs hℓ, smul_sub, smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul]
  have hWnn : ∀ z : Pos d, 0 ≤ rieszPotential s z := fun z => by
    simp only [rieszPotential, hs.ne', ite_false]; positivity
  have hhm := measurable_bumpH hGm ε R
  rw [lintegral_smul_eq hℓ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ Y, ENNReal.ofReal (ℓ ^ d) *
        (ENNReal.ofReal (rieszPotential s (x - ℓ • Y)) * spatialDensityL F (ℓ • Y))
      = ∫⁻ Y, ENNReal.ofReal (ℓ ^ (-s)) * (ENNReal.ofReal (rieszPotential s (ℓ⁻¹ • x - Y)) *
          (ENNReal.ofReal (ℓ ^ d) * spatialDensityL F (ℓ • Y))) := by
        refine lintegral_congr fun Y => ?_
        rw [hW, ENNReal.ofReal_mul (Real.rpow_nonneg hℓ.le _)]
        ring
    _ ≤ ∫⁻ Y, ENNReal.ofReal (ℓ ^ (-s)) * (ENNReal.ofReal (rieszPotential s (ℓ⁻¹ • x - Y)) *
          h (Y - a)) := lintegral_mono fun Y => by gcongr; exact hstep1 Y
    _ = ENNReal.ofReal (ℓ ^ (-s)) *
          ∫⁻ Y, ENNReal.ofReal (rieszPotential s ((ℓ⁻¹ • x - a) - Y)) * h Y := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [← lintegral_add_right_eq_self (μ := (volume : Measure (Pos d))) (fun Y =>
          ENNReal.ofReal (rieszPotential s (ℓ⁻¹ • x - Y)) * h (Y - a)) a]
        refine lintegral_congr fun Y => ?_
        simp only [add_sub_cancel_right]
        congr 3
        abel
    _ ≤ ENNReal.ofReal (ℓ ^ (-s)) * ENNReal.ofReal ((1 / s) *
          ((M + ε * (volume (Metric.closedBall (0 : Pos d) R)).toReal) *
            (r ^ ((d : ℝ) - s) * KineticRiesz.LaneA.nearConst d (s - 1)) +
          r ^ (-s) * (1 + ε * (volume (Metric.closedBall (0 : Phase d) R)).toReal))) := by
        gcongr
        exact conv_bound hd hs hsd hhm (bumpH_le hGm hρG hM0 hε) (lintegral_bumpH_le hGm hε hmass)
          (by positivity) (by positivity) hr _
    _ = _ := (ENNReal.ofReal_mul (Real.rpow_nonneg hℓ.le _)).symm


end KineticRiesz.Impl.LaneH
