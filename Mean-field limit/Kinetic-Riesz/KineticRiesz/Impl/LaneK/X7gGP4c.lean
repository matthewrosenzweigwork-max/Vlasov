module

public import KineticRiesz.Impl.LaneD.X7gNear
public import KineticRiesz.Impl.LaneD.X7gFar
public import KineticRiesz.Impl.LaneD.X7gBal
public import KineticRiesz.Impl.LaneK.X7gSmallTime

/-!
# X7g node GP.4c, sub-step c6: assembly of the per-group bound (source l.8807-8856)

Assembles the GP.4c export (shared/X7gGP4c_stmt_v2.txt) from:
* the time split of the group integral into a near part `|y| < R` and a far part `|y| ≥ R`
  (`group_split`, using the global flow `Y` from `LaneH.charFlow_eq_flow_mp`, which equals `Φ`
  on the time range);
* D's `near_part_time_le` and `far_part_le` (c4, c5);
* the balancing identity `globalP_balance` (GP.4d) with `R = (X W^3)^{-1/(d-1)}`, `X = Δ min(W,A)^d`;
* c7 `small_velocity_time_le` (conclusion (iii)).
The mass hypothesis enters only through `M₁` in c7; the main conclusion uses `E₀` and `N₀`.
Δ = 0 is trivial (the time integral runs over a null set).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneK.X7gGP4c

open Set MeasureTheory Metric
open scoped ENNReal NNReal

/-- The near-part constant: the constant of D's `near_part_time_le` with the slab sum replaced by `N₀`. -/
noncomputable def nearK (d : ℕ) (s M₀ N₀ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (3 * Real.sqrt (d : ℝ)) ^ d) * volume (ball (0 : Pos d) 1) *
    (ENNReal.ofReal M₀ + ENNReal.ofReal N₀) * ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ

theorem nearK_ne_top {d : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < (d : ℝ)) (M₀ N₀ : ℝ) :
    nearK d s M₀ N₀ ≠ ⊤ := by
  unfold nearK
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_ball_lt_top.ne) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩))
    (KineticRiesz.Impl.LaneD.X7g.lintegral_unitBall_rieszForce_lt_top hs0 hsd).ne

/-- The constant of the main conclusion (before the `|C₇|` shift that absorbs c7). -/
noncomputable def mainConst (d : ℕ) (s M₀ N₀ E₀ : ℝ) : ℝ :=
  2 * ((nearK d s M₀ N₀).toReal + 4 * |E₀| * ((s + 1) / s))

theorem mainConst_nonneg {d : ℕ} {s : ℝ} (hs0 : 0 < s) (M₀ N₀ E₀ : ℝ) :
    0 ≤ mainConst d s M₀ N₀ E₀ := by
  unfold mainConst
  have h1 : 0 ≤ (s + 1) / s := div_nonneg (by linarith) hs0.le
  have h2 : 0 ≤ 4 * |E₀| * ((s + 1) / s) :=
    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) h1
  exact mul_nonneg (by norm_num) (add_nonneg ENNReal.toReal_nonneg h2)

/-- The near part of the split, in the form of D's `near_part_time_le` right-hand side. -/
theorem near_rhs_le {d : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < (d : ℝ)) (M₀ N₀ D Rp Δ : ℝ)
    {S : ℝ≥0∞} (hS : S ≤ ENNReal.ofReal N₀) (hD : 0 ≤ D) (hRp : 0 ≤ Rp) :
    ENNReal.ofReal (2 * (3 * Real.sqrt (d : ℝ)) ^ d) * volume (ball (0 : Pos d) 1) *
        (ENNReal.ofReal M₀ + S) * ENNReal.ofReal D *
        (ENNReal.ofReal Rp * ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ) * ENNReal.ofReal Δ
      ≤ ENNReal.ofReal ((nearK d s M₀ N₀).toReal * (D * Rp * Δ)) := by
  have hfin := nearK_ne_top hs0 hsd M₀ N₀
  have hk : nearK d s M₀ N₀ = ENNReal.ofReal (2 * (3 * Real.sqrt (d : ℝ)) ^ d) *
      volume (ball (0 : Pos d) 1) * (ENNReal.ofReal M₀ + ENNReal.ofReal N₀) *
      ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ := rfl
  calc ENNReal.ofReal (2 * (3 * Real.sqrt (d : ℝ)) ^ d) * volume (ball (0 : Pos d) 1) *
        (ENNReal.ofReal M₀ + S) * ENNReal.ofReal D *
        (ENNReal.ofReal Rp * ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ) * ENNReal.ofReal Δ
      = (ENNReal.ofReal (2 * (3 * Real.sqrt (d : ℝ)) ^ d) * volume (ball (0 : Pos d) 1) *
        (ENNReal.ofReal M₀ + S) * ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ) *
        (ENNReal.ofReal D * ENNReal.ofReal Rp * ENNReal.ofReal Δ) := by ring
    _ ≤ (ENNReal.ofReal (2 * (3 * Real.sqrt (d : ℝ)) ^ d) * volume (ball (0 : Pos d) 1) *
        (ENNReal.ofReal M₀ + ENNReal.ofReal N₀) * ∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ) *
        (ENNReal.ofReal D * ENNReal.ofReal Rp * ENNReal.ofReal Δ) := by gcongr
    _ = nearK d s M₀ N₀ * ENNReal.ofReal (D * Rp * Δ) := by
        rw [hk, ENNReal.ofReal_mul (mul_nonneg hD hRp), ENNReal.ofReal_mul hD]
    _ = ENNReal.ofReal (nearK d s M₀ N₀).toReal * ENNReal.ofReal (D * Rp * Δ) := by
        rw [ENNReal.ofReal_toReal hfin]
    _ = ENNReal.ofReal ((nearK d s M₀ N₀).toReal * (D * Rp * Δ)) :=
        (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm

/-- The shift of the near-part indicator: `1_{B(c,R)}(u) ‖K(u - c)‖ₑ = 1_{B(0,R)}(u - c) ‖K‖ₑ`. -/
theorem near_shift {d : ℕ} {s R : ℝ} (c u : Pos d) :
    (ball c R).indicator (fun x => ‖rieszForce s (x - c)‖ₑ) u =
      (ball (0 : Pos d) R).indicator (fun y => ‖rieszForce s y‖ₑ) (u - c) := by
  by_cases h : ‖u - c‖ < R
  · have h1 : u ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using h
    have h2 : u - c ∈ ball (0 : Pos d) R := by simpa [mem_ball, dist_eq_norm] using h
    rw [indicator_of_mem h1, indicator_of_mem h2]
  · have h1 : u ∉ ball c R := by simpa [mem_ball, dist_eq_norm] using h
    have h2 : u - c ∉ ball (0 : Pos d) R := by simpa [mem_ball, dist_eq_norm] using h
    rw [indicator_of_notMem h1, indicator_of_notMem h2]

/-- Near summand in the flow `Y`. -/
noncomputable def nearY {d : ℕ} (s R : ℝ) (G : Set (Phase d)) (f₀ : Phase d → ℝ)
    (Y : ℝ → Phase d → Phase d) (z₀ : Phase d) (t : ℝ) (z : Phase d) : ℝ≥0∞ :=
  G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
    (ball (0 : Pos d) R).indicator (fun y => ‖rieszForce s y‖ₑ) ((Y t z).1 - (Y t z₀).1)

/-- Far summand in the flow `Y`. -/
noncomputable def farY {d : ℕ} (s R : ℝ) (G : Set (Phase d)) (f₀ : Phase d → ℝ)
    (Y : ℝ → Phase d → Phase d) (z₀ : Phase d) (t : ℝ) (z : Phase d) : ℝ≥0∞ :=
  G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
    (ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ) ((Y t z).1 - (Y t z₀).1)

/-- The time-integrated split of a group integral into the near part and the far part. -/
theorem group_split {d : ℕ} {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f₀ : Phase d → ℝ} {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ}
    (hf : IsSmoothRieszSol s 1 f₀ 0 b f) {Φ : ℝ → Phase d → Phase d}
    (hΦ : IsSmoothCharFlow s 1 f 0 b Φ) {a₁ Δ : ℝ} (hI : Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) b)
    (z₀ : Phase d) {G : Set (Phase d)} (hG : MeasurableSet G) {R : ℝ} :
    ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z in G, ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z)
      = (∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
            (ball (Φ t z₀).1 R).indicator (fun x => ‖rieszForce s (x - (Φ t z₀).1)‖ₑ) (Φ t z).1) +
        ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
            (ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ)
              ((Φ t z).1 - (Φ t z₀).1) := by
  obtain ⟨Y, -, hYc, -, -, -, hΦY, -⟩ :=
    KineticRiesz.Impl.LaneH.charFlow_eq_flow_mp hs hb le_rfl hb.le hf hΦ
  have hK : Measurable (fun y : Pos d => ‖rieszForce s y‖ₑ) :=
    KineticRiesz.Impl.LaneK.X7gMeas.measurable_enorm_rieszForce s
  have hgGm : Measurable (G.indicator (fun z => ENNReal.ofReal (f₀ z))) :=
    KineticRiesz.Impl.LaneK.X7gMeas.measurable_group_indicator hb hf hG
  have hYx : Continuous (fun p : ℝ × Phase d => (Y p.1 p.2).1 - (Y p.1 z₀).1) :=
    hYc.fst.sub (hYc.comp (continuous_fst.prodMk continuous_const)).fst
  have hFkm : Measurable ((ball (0 : Pos d) R).indicator (fun y => ‖rieszForce s y‖ₑ)) :=
    hK.indicator measurableSet_ball
  have hFam : Measurable ((ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ)) :=
    hK.indicator measurableSet_ball.compl
  have hHn : Measurable (fun p : ℝ × Phase d => nearY s R G f₀ Y z₀ p.1 p.2) :=
    (hgGm.comp measurable_snd).mul (hFkm.comp hYx.measurable)
  have hHf : Measurable (fun p : ℝ × Phase d => farY s R G f₀ Y z₀ p.1 p.2) :=
    (hgGm.comp measurable_snd).mul (hFam.comp hYx.measurable)
  have hHnt : ∀ t : ℝ, Measurable (nearY s R G f₀ Y z₀ t) := fun t =>
    hHn.comp (measurable_const.prodMk measurable_id)
  have hHft : ∀ t : ℝ, Measurable (farY s R G f₀ Y z₀ t) := fun t =>
    hHf.comp (measurable_const.prodMk measurable_id)
  have hAm : Measurable (fun t : ℝ => ∫⁻ z, nearY s R G f₀ Y z₀ t z) :=
    hHn.lintegral_prod_right'
  have hsum : ∀ y : Pos d, (ball (0 : Pos d) R).indicator (fun y => ‖rieszForce s y‖ₑ) y +
      (ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ) y = ‖rieszForce s y‖ₑ := by
    intro y
    by_cases h : y ∈ ball (0 : Pos d) R <;> simp [h]
  have hpt : ∀ t ∈ Icc a₁ (a₁ + Δ), ∫⁻ z in G, ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z)
      = ∫⁻ z, (nearY s R G f₀ Y z₀ t z + farY s R G f₀ Y z₀ t z) := by
    intro t ht
    rw [← lintegral_indicator hG]
    refine lintegral_congr fun z => ?_
    simp only [hΦY t (hI ht)]
    unfold nearY farY
    by_cases hz : z ∈ G
    · simp only [indicator_of_mem hz]
      rw [← mul_add, hsum, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm]
    · simp [indicator_of_notMem hz]
  have hsum3 : ∀ t ∈ Icc a₁ (a₁ + Δ), ∫⁻ z, (nearY s R G f₀ Y z₀ t z + farY s R G f₀ Y z₀ t z)
      = (∫⁻ z, nearY s R G f₀ Y z₀ t z) + ∫⁻ z, farY s R G f₀ Y z₀ t z :=
    fun t _ => by
      rw [lintegral_add_left (hHnt t)]
  have e2 : ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, nearY s R G f₀ Y z₀ t z =
      ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
        (ball (Φ t z₀).1 R).indicator (fun x => ‖rieszForce s (x - (Φ t z₀).1)‖ₑ) (Φ t z).1 :=
    setLIntegral_congr_fun measurableSet_Icc fun t ht => lintegral_congr fun z => by
      simp only [nearY, hΦY t (hI ht), near_shift]
  have e3 : ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, farY s R G f₀ Y z₀ t z =
      ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
        (ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ)
          ((Φ t z).1 - (Φ t z₀).1) :=
    setLIntegral_congr_fun measurableSet_Icc fun t ht => lintegral_congr fun z => by
      simp only [farY, hΦY t (hI ht)]
  calc ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z in G, ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z)
      = ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, (nearY s R G f₀ Y z₀ t z + farY s R G f₀ Y z₀ t z) :=
        setLIntegral_congr_fun measurableSet_Icc hpt
    _ = ∫⁻ t in Icc a₁ (a₁ + Δ), ((∫⁻ z, nearY s R G f₀ Y z₀ t z) + ∫⁻ z, farY s R G f₀ Y z₀ t z) :=
        setLIntegral_congr_fun measurableSet_Icc hsum3
    _ = (∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, nearY s R G f₀ Y z₀ t z) +
        ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, farY s R G f₀ Y z₀ t z :=
        lintegral_add_left hAm _
    _ = (∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
            (ball (Φ t z₀).1 R).indicator (fun x => ‖rieszForce s (x - (Φ t z₀).1)‖ₑ) (Φ t z).1) +
        ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
            (ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ)
              ((Φ t z).1 - (Φ t z₀).1) := by
        rw [e2, e3]

/-- The far-part constant: `|E|/W² · 2/(W-2) · (s+1)/s · R^{-s} ≤ 4|E|(s+1)/s · W^{-3} R^{-s}` for `W ≥ 4`. -/
theorem far_real {s E W R : ℝ} (hs0 : 0 < s) (hW : 4 ≤ W) (hR : 0 ≤ R) :
    |E| / W ^ 2 * (2 / (W - 2) * ((s + 1) / s) * R ^ (-s)) ≤
      4 * |E| * ((s + 1) / s) * (W ^ (-3 : ℝ) * R ^ (-s)) := by
  have hW0 : 0 < W := by linarith
  have hc : 0 ≤ (s + 1) / s := div_nonneg (by linarith) hs0.le
  have hB : 2 / (W - 2) ≤ 4 / W := by
    rw [div_le_div_iff₀ (by linarith) hW0]
    linarith
  have hW3 : W ^ (-3 : ℝ) = (W ^ 2 * W)⁻¹ := by
    rw [Real.rpow_neg hW0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have h1 : 2 / (W - 2) * ((s + 1) / s) * R ^ (-s) ≤ 4 / W * ((s + 1) / s) * R ^ (-s) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hc) (Real.rpow_nonneg hR _)
  have h2 : |E| / W ^ 2 * (2 / (W - 2) * ((s + 1) / s) * R ^ (-s)) ≤
      |E| / W ^ 2 * (4 / W * ((s + 1) / s) * R ^ (-s)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : |E| / W ^ 2 * (4 / W * ((s + 1) / s) * R ^ (-s)) =
      4 * |E| * ((s + 1) / s) * (W ^ (-3 : ℝ) * R ^ (-s)) := by
    rw [hW3]
    ring
  linarith

/-- The balancing inequality (GP.4d) with the two constants. -/
theorem balance_real {d : ℕ} (hd : 2 ≤ d) {s X W κ1 κf : ℝ} (hX : 0 < X) (hW : 0 < W)
    (hκ1 : 0 ≤ κ1) (hκf : 0 ≤ κf) :
    κ1 * (X * ((X * W ^ (3 : ℝ)) ^ (-1 / ((d : ℝ) - 1))) ^ ((d : ℝ) - 1 - s)) +
        κf * (W ^ (-3 : ℝ) * ((X * W ^ (3 : ℝ)) ^ (-1 / ((d : ℝ) - 1))) ^ (-s)) ≤
      2 * (κ1 + κf) * X ^ (s / ((d : ℝ) - 1)) * W ^ (-3 + 3 * (s / ((d : ℝ) - 1))) := by
  have hbal := KineticRiesz.Impl.LaneD.X7g.globalP_balance (s := s) hd hX hW
  have hR0 : 0 ≤ (X * W ^ (3 : ℝ)) ^ (-1 / ((d : ℝ) - 1)) :=
    Real.rpow_nonneg (mul_nonneg hX.le (Real.rpow_nonneg hW.le _)) _
  have ha : 0 ≤ X * ((X * W ^ (3 : ℝ)) ^ (-1 / ((d : ℝ) - 1))) ^ ((d : ℝ) - 1 - s) :=
    mul_nonneg hX.le (Real.rpow_nonneg hR0 _)
  have hb0 : 0 ≤ W ^ (-3 : ℝ) * ((X * W ^ (3 : ℝ)) ^ (-1 / ((d : ℝ) - 1))) ^ (-s) :=
    mul_nonneg (Real.rpow_nonneg hW.le _) (Real.rpow_nonneg hR0 _)
  have key : 2 * (κ1 + κf) * X ^ (s / ((d : ℝ) - 1)) * W ^ (-3 + 3 * (s / ((d : ℝ) - 1))) =
      (κ1 + κf) * (X * ((X * W ^ (3 : ℝ)) ^ (-1 / ((d : ℝ) - 1))) ^ ((d : ℝ) - 1 - s) +
        W ^ (-3 : ℝ) * ((X * W ^ (3 : ℝ)) ^ (-1 / ((d : ℝ) - 1))) ^ (-s)) := by
    rw [hbal]
    ring
  rw [key]
  nlinarith [mul_nonneg hκ1 hb0, mul_nonneg hκf ha]

/-- The main conclusion for `Δ > 0`: the near and far parts, balanced. -/
theorem conj1_main {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    (M₀ N₀ E₀ C : ℝ) (hC : mainConst d s M₀ N₀ E₀ ≤ C)
    {f₀ : Phase d → ℝ} (hf0 : ∀ z, 0 ≤ f₀ z) (hM₀ : ∀ z, f₀ z ≤ M₀) (hc₀ : HasCompactSupport f₀)
    (hE₀ : (∫ z, ‖z.2‖ ^ 2 * f₀ z) +
      (∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) ≤ E₀)
    (hN₀ : (∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal N₀)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {a₁ Δ A W : ℝ} (z₀ : Phase d) (hΔ : 0 < Δ) (hI : Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) b)
    (hstop : ∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1)
    (hA : ∀ z, ‖(Φ a₁ z).2 - z.2‖ ≤ A - 2) (hW : 4 ≤ W) :
    (∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z in {z : Phase d | W ≤ min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ ∧
        min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ < 2 * W},
      ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z))
      ≤ ENNReal.ofReal (C * (Δ * (min W A) ^ d) ^ (s / ((d : ℝ) - 1)) *
          W ^ (-3 + 3 * (s / ((d : ℝ) - 1)))) := by
  have hd2 : 2 ≤ d := by
    have h1 : (1 : ℝ) < d := by linarith
    have h2 : 1 < d := by exact_mod_cast h1
    omega
  have hs : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0, by linarith⟩
  have hI' : a₁ ∈ Icc (0 : ℝ) b := hI ⟨le_rfl, by linarith⟩
  have hW0 : (0 : ℝ) < W := by linarith
  have hW2 : (2 : ℝ) < W := by linarith
  set G : Set (Phase d) := {z : Phase d | W ≤ min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ ∧
    min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ < 2 * W} with hGdef
  have hGm : MeasurableSet G :=
    KineticRiesz.Impl.LaneK.X7gMeas.measurableSet_group_dyadic hs hb hf hΦ hI' z₀ W
  have hGW : ∀ z ∈ G, min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ < 2 * W := fun z hz => hz.2
  have hGW1 : ∀ z ∈ G, W ≤ ‖(Φ a₁ z).2‖ := fun z hz => le_trans hz.1 (min_le_left _ _)
  have hGW2 : ∀ z ∈ G, W ≤ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ :=
    fun z hz => le_trans hz.1 (min_le_right _ _)
  have hA2 : (2 : ℝ) ≤ A := by linarith [le_trans (norm_nonneg _) (hA z₀)]
  have hD0 : (0 : ℝ) < (min W A) ^ d := pow_pos (lt_min hW0 (by linarith)) d
  have hXpos : (0 : ℝ) < Δ * (min W A) ^ d := mul_pos hΔ hD0
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (Δ * (min W A) ^ d * W ^ (3 : ℝ)) ^ (-1 / ((d : ℝ) - 1)) :=
    ⟨_, rfl⟩
  have hRpos : 0 < R := by
    rw [hR]
    exact Real.rpow_pos_of_pos (mul_pos hXpos (Real.rpow_pos_of_pos hW0 _)) _
  have hsplit := group_split hs hb hf hΦ hI z₀ hGm (R := R)
  have hnear := KineticRiesz.Impl.LaneD.X7g.near_part_time_le (by omega : 1 ≤ d) hs hb hf hΦ hM₀ hI
    hstop hA (by linarith : (1 : ℝ) ≤ W) hGW z₀ hRpos
  have hfar := KineticRiesz.Impl.LaneD.X7g.far_part_le hs0 hsd hf0 hb hf hΦ hc₀ hΔ.le hI hstop hW2
    hGm hGW1 hGW2 hRpos
  have hslab : KineticRiesz.Impl.LaneD.X7g.slabSum f₀ ≤ ENNReal.ofReal N₀ := hN₀
  have hnear' := hnear.trans (near_rhs_le hs0.le hsd M₀ N₀ ((min W A) ^ d)
    (R ^ ((d : ℝ) - 1 - s)) Δ hslab hD0.le (Real.rpow_nonneg hRpos.le _))
  have hBnn : 0 ≤ 2 / (W - 2) * ((s + 1) / s) * R ^ (-s) :=
    mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (by linarith))
      (div_nonneg (by linarith) hs0.le)) (Real.rpow_nonneg hRpos.le _)
  have hnum : ((∫ z, ‖z.2‖ ^ 2 * f₀ z) +
      ∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) / W ^ 2 ≤
      |E₀| / W ^ 2 := by
    gcongr
    exact le_trans hE₀ (le_abs_self E₀)
  have hfar' : ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
        (ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ) ((Φ t z).1 - (Φ t z₀).1)
      ≤ ENNReal.ofReal (|E₀| / W ^ 2 * (2 / (W - 2) * ((s + 1) / s) * R ^ (-s))) := by
    refine hfar.trans ?_
    rw [ENNReal.ofReal_mul' hBnn]
    gcongr
  have hκf : 0 ≤ 4 * |E₀| * ((s + 1) / s) :=
    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (div_nonneg (by linarith) hs0.le)
  have hκ1 : 0 ≤ (nearK d s M₀ N₀).toReal := ENNReal.toReal_nonneg
  have hbal := balance_real (s := s) hd2 hXpos hW0 hκ1 hκf
  rw [← hR] at hbal
  have hfarR := far_real (E := E₀) hs0 hW hRpos.le
  have hP : 0 ≤ (Δ * (min W A) ^ d) ^ (s / ((d : ℝ) - 1)) * W ^ (-3 + 3 * (s / ((d : ℝ) - 1))) :=
    mul_nonneg (Real.rpow_nonneg hXpos.le _) (Real.rpow_nonneg hW0.le _)
  have hCP := mul_le_mul_of_nonneg_right hC hP
  unfold mainConst at hCP
  have hmain : (nearK d s M₀ N₀).toReal * ((min W A) ^ d * R ^ ((d : ℝ) - 1 - s) * Δ) +
      |E₀| / W ^ 2 * (2 / (W - 2) * ((s + 1) / s) * R ^ (-s)) ≤
      C * (Δ * (min W A) ^ d) ^ (s / ((d : ℝ) - 1)) * W ^ (-3 + 3 * (s / ((d : ℝ) - 1))) := by
    linarith [hbal, hfarR, hCP]
  calc ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z in G, ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z)
      = (∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
            (ball (Φ t z₀).1 R).indicator (fun x => ‖rieszForce s (x - (Φ t z₀).1)‖ₑ) (Φ t z).1) +
        ∫⁻ t in Icc a₁ (a₁ + Δ), ∫⁻ z, G.indicator (fun z => ENNReal.ofReal (f₀ z)) z *
            (ball (0 : Pos d) R)ᶜ.indicator (fun y => ‖rieszForce s y‖ₑ) ((Φ t z).1 - (Φ t z₀).1) :=
        hsplit
    _ ≤ ENNReal.ofReal ((nearK d s M₀ N₀).toReal * ((min W A) ^ d * R ^ ((d : ℝ) - 1 - s) * Δ)) +
        ENNReal.ofReal (|E₀| / W ^ 2 * (2 / (W - 2) * ((s + 1) / s) * R ^ (-s))) :=
        add_le_add hnear' hfar'
    _ = ENNReal.ofReal ((nearK d s M₀ N₀).toReal * ((min W A) ^ d * R ^ ((d : ℝ) - 1 - s) * Δ) +
        |E₀| / W ^ 2 * (2 / (W - 2) * ((s + 1) / s) * R ^ (-s))) :=
        (ENNReal.ofReal_add
          (mul_nonneg hκ1 (mul_nonneg (mul_nonneg hD0.le (Real.rpow_nonneg hRpos.le _)) hΔ.le))
          (mul_nonneg (by positivity) hBnn)).symm
    _ ≤ ENNReal.ofReal (C * (Δ * (min W A) ^ d) ^ (s / ((d : ℝ) - 1)) *
          W ^ (-3 + 3 * (s / ((d : ℝ) - 1)))) := ENNReal.ofReal_le_ofReal hmain

theorem gp4c_export :
∀ (d : ℕ) (s : ℝ), 0 < s → s + 1 < (d : ℝ) →
∀ (M₀ E₀ N₀ M₁ : ℝ), ∃ C : ℝ,
  ∀ f₀ : Phase d → ℝ,
    (∀ z, 0 ≤ f₀ z) → (∀ z, f₀ z ≤ M₀) → HasCompactSupport f₀ →
    (∫ z, ‖z.2‖ ^ 2 * f₀ z) + (∫ q : Phase d × Phase d, rieszPotential s (q.1.1 - q.2.1) * (f₀ q.1 * f₀ q.2)) ≤ E₀ →
    ((∑' ν : Fin d → ℤ, ⨆ z ∈ velocitySlab ν, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal N₀) →
    ((∫⁻ z, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal M₁) →
  ∀ (b : ℝ), 0 < b → ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 b f →
  ∀ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 b Φ →
  ∀ (a₁ Δ A W : ℝ) (z₀ : Phase d), 0 ≤ Δ → Icc a₁ (a₁ + Δ) ⊆ Icc (0 : ℝ) b →
    (∀ t ∈ Icc a₁ (a₁ + Δ), ∀ z, ‖(Φ t z).2 - (Φ a₁ z).2‖ ≤ 1) →
    (∀ z, ‖(Φ a₁ z).2 - z.2‖ ≤ A - 2) → 4 ≤ W →
    (∫⁻ t in Icc a₁ (a₁ + Δ),
        ∫⁻ z in {z : Phase d | W ≤ min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ ∧
                               min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ < 2 * W},
          ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z))
      ≤ ENNReal.ofReal (C * (Δ * (min W A) ^ d) ^ (s / ((d : ℝ) - 1)) * W ^ (-3 + 3 * (s / ((d : ℝ) - 1))))
    ∧
    (∫⁻ t in Icc a₁ (a₁ + Δ),
        ∫⁻ z in {z : Phase d | min ‖(Φ a₁ z).2‖ ‖(Φ a₁ z).2 - (Φ a₁ z₀).2‖ < 4},
          ENNReal.ofReal (‖rieszForce s ((Φ t z).1 - (Φ t z₀).1)‖ * f₀ z))
      ≤ ENNReal.ofReal (C * Δ)
  := by
  intro d s hs0 hsd M₀ E₀ N₀ M₁
  obtain ⟨C7, hC7⟩ :=
    KineticRiesz.Impl.LaneK.X7gSmall.small_velocity_time_le (d := d) hs0 hsd M₀ N₀ M₁
  refine ⟨|C7| + mainConst d s M₀ N₀ E₀, ?_⟩
  intro f₀ hf0 hM₀ hc₀ hE₀ hN₀ hM₁ b hb f hf Φ hΦ a₁ Δ A W z₀ hΔ hI hstop hA hW
  refine ⟨?_, ?_⟩
  · rcases hΔ.eq_or_lt with h0 | hpos
    · subst h0
      have hvol : volume (Icc a₁ (a₁ + 0)) = 0 := by simp
      rw [setLIntegral_measure_zero _ _ hvol]
      exact zero_le
    · exact conj1_main (d := d) hs0 hsd M₀ N₀ E₀ (|C7| + mainConst d s M₀ N₀ E₀)
        (by linarith [abs_nonneg C7]) hf0 hM₀ hc₀ hE₀ hN₀ hb hf hΦ z₀ hpos hI hstop hA hW
  · have h := hC7 f₀ hf0 hM₀ hc₀ hN₀ hM₁ b hb f hf Φ hΦ a₁ Δ A z₀ hΔ hI hstop hA
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self C7, mainConst_nonneg (d := d) hs0 M₀ N₀ E₀]) hΔ

end KineticRiesz.Impl.LaneK.X7gGP4c
