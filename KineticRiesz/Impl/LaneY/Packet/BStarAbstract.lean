module

public import KineticRiesz.Impl.LaneY.Packet.BStarKernel

/-! # lem:packet S-C3 (`b_star_absorption`), part 3: the scalar absorption machinery
Author: Lane Y (Claude Sonnet 5.5), 2026-12-16. Integration owner: H. Reviewer: Q.
Real-variable facts used by the three steps `k = 1, 2, 3` of source l.7403-7419; no state, no `Z`, no `E`:
* `sup_step_fin`: if `X u ≤ |λ| (τ-u) ∫ a (1-v)^(-δ) w` for every continuous `w` dominating `M R`, with `R` continuous,
  then `{X u/(τ-u)}` is bounded above (the finiteness of `b_k^*`, source l.7407-7408: "finite for each τ < 1 by smoothness");
* `sup_step_ref`: if moreover `R v ≤ c (τ-v)`, then `X u/(τ-u) ≤ |λ| M c/(s-δ)` (source l.7414-7416, via `weight_integral_le`);
* `absorption_scheme`: the whole of part 1 of S-C3 for abstract nonnegative functions `g1s, g1, g2, g3` (finiteness of the four sups and the
  three inequalities with the explicit constant 3), from the three Green-kernel steps and the shift relation `g1 ≤ g1s + (1-u/τ)`;
* `absorb_real`: the successive absorption `k = 1, 2, 3` of source l.7417-7426 for the explicit constant `e = 3|λ|M/(s-δ) ≤ 1/2`. -/

set_option autoImplicit false

public section

open Set MeasureTheory intervalIntegral

namespace KineticRiesz.Impl.LaneY.Packet

/-- Finiteness of the sup quotients from the Green-kernel estimate with a continuous crude majorant. -/
theorem sup_step_fin {τ s δ lam M : ℝ} {X R : ℝ → ℝ} (hRc : ContinuousOn R (Icc 0 τ))
    (hX : ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 τ) → (∀ v ∈ Icc (0 : ℝ) τ, M * R v ≤ w v) →
      ∀ u ∈ Icc (0 : ℝ) τ, X u ≤ |lam| * ((τ - u) *
        ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v))) :
    BddAbove (gapQuotSet τ X) := by
  refine ⟨|lam| * ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * (M * R v)), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hpos : 0 < τ - u := by linarith [hu.2]
  have h := hX (fun v => M * R v) (continuousOn_const.mul hRc) (fun v _ => le_rfl) u ⟨hu.1, hu.2.le⟩
  show X u / (τ - u) ≤ _
  rw [div_le_iff₀ hpos]
  calc X u ≤ _ := h
    _ = _ := by ring

/-- Refined quotient bound: `R v ≤ c (τ - v)` gives `X u/(τ-u) ≤ |λ| M c/(s-δ)` (source l.7414-7416). -/
theorem sup_step_ref {τ s δ lam M c : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hδ : δ < s) (hM0 : 0 ≤ M)
    (hc : 0 ≤ c) {X R : ℝ → ℝ} (hR : ∀ v ∈ Icc (0 : ℝ) τ, R v ≤ c * (τ - v))
    (hX : ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 τ) → (∀ v ∈ Icc (0 : ℝ) τ, M * R v ≤ w v) →
      ∀ u ∈ Icc (0 : ℝ) τ, X u ≤ |lam| * ((τ - u) *
        ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v))) :
    ∀ u ∈ Ico (0 : ℝ) τ, X u / (τ - u) ≤ |lam| * M * c / (s - δ) := by
  intro u hu
  have hpos : 0 < τ - u := by linarith [hu.2]
  have h := hX (fun v => (M * c) * (τ - v))
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
    (fun v hv => (mul_le_mul_of_nonneg_left (hR v hv) hM0).trans_eq (by ring)) u ⟨hu.1, hu.2.le⟩
  have hw := weight_integral_le (s := s) (δ := δ) hτ hτ1 hδ (mul_nonneg hM0 hc)
  rw [div_le_iff₀ hpos]
  calc X u ≤ |lam| * ((τ - u) * ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) *
        ((1 - v) ^ (-δ) * ((M * c) * (τ - v)))) := h
    _ ≤ |lam| * ((τ - u) * ((M * c) / (s - δ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hpos.le) (abs_nonneg _)
    _ = |lam| * M * c / (s - δ) * (τ - u) := by ring

theorem sq_le_self_of_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ^ 2 ≤ t := by nlinarith

theorem cube_le_self_of_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ^ 3 ≤ t := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

/-- The pointwise majorant of the `k = 2` integrand: `g2 + g1² ≤ (b2 + b1²)(τ-v)` from `g_k ≤ b_k (τ-v)`, `0 ≤ τ-v ≤ 1`. -/
theorem comb_R2 {g1 g2 b1 b2 t : ℝ} (hg0 : 0 ≤ g1) (h1 : g1 ≤ b1 * t) (h2 : g2 ≤ b2 * t)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : g2 + g1 ^ 2 ≤ (b2 + b1 ^ 2) * t := by
  have hb1 : 0 ≤ b1 * t := hg0.trans h1
  have : g1 ^ 2 ≤ b1 ^ 2 * t :=
    calc g1 ^ 2 ≤ (b1 * t) ^ 2 := pow_le_pow_left₀ hg0 h1 2
      _ = b1 ^ 2 * t ^ 2 := by ring
      _ ≤ b1 ^ 2 * t := mul_le_mul_of_nonneg_left (sq_le_self_of_le_one ht0 ht1) (sq_nonneg _)
  linarith

/-- The pointwise majorant of the `k = 3` integrand. -/
theorem comb_R3 {g1 g2 g3 b1 b2 b3 t : ℝ} (hg0 : 0 ≤ g1) (hb2 : 0 ≤ b2) (hb1 : 0 ≤ b1)
    (h1 : g1 ≤ b1 * t) (h2 : g2 ≤ b2 * t) (h3 : g3 ≤ b3 * t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    g3 + 3 * (g2 * g1) + g1 ^ 3 ≤ (b3 + 3 * (b2 * b1) + b1 ^ 3) * t := by
  have hq : g2 * g1 ≤ b2 * b1 * t :=
    calc g2 * g1 ≤ (b2 * t) * (b1 * t) := mul_le_mul h2 h1 hg0 (mul_nonneg hb2 ht0)
      _ = b2 * b1 * t ^ 2 := by ring
      _ ≤ b2 * b1 * t := mul_le_mul_of_nonneg_left (sq_le_self_of_le_one ht0 ht1) (mul_nonneg hb2 hb1)
  have hr : g1 ^ 3 ≤ b1 ^ 3 * t :=
    calc g1 ^ 3 ≤ (b1 * t) ^ 3 := pow_le_pow_left₀ hg0 h1 3
      _ = b1 ^ 3 * t ^ 3 := by ring
      _ ≤ b1 ^ 3 * t := mul_le_mul_of_nonneg_left (cube_le_self_of_le_one ht0 ht1) (pow_nonneg hb1 3)
  linarith

/-- The final inequalities with the explicit constant `3`. -/
theorem assemble_real {ε bs b1 b2 b3 τ : ℝ} (hε0 : 0 ≤ ε) (hbs0 : 0 ≤ bs) (hb10 : 0 ≤ b1)
    (hb20 : 0 ≤ b2) (hb30 : 0 ≤ b3) (hτ : 0 < τ)
    (h1a : bs ≤ ε * b1) (h1b : b1 ≤ bs + 1 / τ) (h2 : b2 ≤ ε * (b2 + b1 ^ 2))
    (h3 : b3 ≤ ε * (b3 + 3 * (b2 * b1) + b1 ^ 3)) :
    bs ≤ 3 * ε * (bs + 1 / τ) ∧ bs ≤ 3 * ε * b1 ∧ b2 ≤ 3 * ε * (b2 + b1 ^ 2) ∧
      b3 ≤ 3 * ε * (b3 + b1 ^ 3 + b1 * b2) := by
  have hτi : 0 ≤ 1 / τ := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1b hε0, mul_nonneg hε0 (add_nonneg hbs0 hτi)]
  · nlinarith [mul_nonneg hε0 hb10]
  · nlinarith [mul_nonneg hε0 hb20, mul_nonneg hε0 (sq_nonneg b1)]
  · nlinarith [mul_nonneg hε0 hb30, mul_nonneg hε0 (pow_nonneg hb10 3), mul_nonneg hε0 (mul_nonneg hb10 hb20)]

/-- **Part 1 of S-C3 for abstract data**: finiteness of the four sups and the three absorption inequalities of source l.7409-7419. -/
theorem absorption_scheme {τ s δ lam M : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hδ : δ < s) (hM0 : 0 ≤ M)
    {g1s g1 g2 g3 : ℝ → ℝ} (hg1s0 : ∀ u, 0 ≤ g1s u) (hg10 : ∀ u, 0 ≤ g1 u) (hg20 : ∀ u, 0 ≤ g2 u)
    (hg30 : ∀ u, 0 ≤ g3 u) (hg1τ : g1 τ ≤ 0) (hg2τ : g2 τ ≤ 0) (hg3τ : g3 τ ≤ 0)
    (hc1 : ContinuousOn g1 (Icc 0 τ)) (hc2 : ContinuousOn g2 (Icc 0 τ)) (hc3 : ContinuousOn g3 (Icc 0 τ))
    (hshift : ∀ u ∈ Ico (0 : ℝ) τ, g1 u / (τ - u) ≤ g1s u / (τ - u) + 1 / τ)
    (hX1 : ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 τ) → (∀ v ∈ Icc (0 : ℝ) τ, M * g1 v ≤ w v) →
      ∀ u ∈ Icc (0 : ℝ) τ, g1s u ≤ |lam| * ((τ - u) *
        ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v)))
    (hX2 : ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 τ) → (∀ v ∈ Icc (0 : ℝ) τ, M * (g2 v + g1 v ^ 2) ≤ w v) →
      ∀ u ∈ Icc (0 : ℝ) τ, g2 u ≤ |lam| * ((τ - u) *
        ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v)))
    (hX3 : ∀ w : ℝ → ℝ, ContinuousOn w (Icc 0 τ) →
      (∀ v ∈ Icc (0 : ℝ) τ, M * (g3 v + 3 * (g2 v * g1 v) + g1 v ^ 3) ≤ w v) →
      ∀ u ∈ Icc (0 : ℝ) τ, g3 u ≤ |lam| * ((τ - u) *
        ∫ v in (0 : ℝ)..τ, (1 - v) ^ (s - 2) * ((1 - v) ^ (-δ) * w v))) :
    BddAbove (gapQuotSet τ g1s) ∧ BddAbove (gapQuotSet τ g1) ∧ BddAbove (gapQuotSet τ g2) ∧
    BddAbove (gapQuotSet τ g3) ∧
    bStar τ g1s ≤ 3 * |lam| * M / (s - δ) * (bStar τ g1s + 1 / τ) ∧
    bStar τ g1s ≤ 3 * |lam| * M / (s - δ) * bStar τ g1 ∧
    bStar τ g1 ≤ bStar τ g1s + 1 / τ ∧
    bStar τ g2 ≤ 3 * |lam| * M / (s - δ) * (bStar τ g2 + bStar τ g1 ^ 2) ∧
    bStar τ g3 ≤ 3 * |lam| * M / (s - δ) * (bStar τ g3 + bStar τ g1 ^ 3 + bStar τ g1 * bStar τ g2) := by
  have hsδ : 0 < s - δ := sub_pos.mpr hδ
  have hbs_fin : BddAbove (gapQuotSet τ g1s) := sup_step_fin (X := g1s) (R := g1) hc1 hX1
  have hb2_fin : BddAbove (gapQuotSet τ g2) :=
    sup_step_fin (X := g2) (R := fun v => g2 v + g1 v ^ 2) (hc2.add (hc1.pow 2)) hX2
  have hb3_fin : BddAbove (gapQuotSet τ g3) :=
    sup_step_fin (X := g3) (R := fun v => g3 v + 3 * (g2 v * g1 v) + g1 v ^ 3)
      ((hc3.add (continuousOn_const.mul (hc2.mul hc1))).add (hc1.pow 3)) hX3
  have hb1_fin : BddAbove (gapQuotSet τ g1) := by
    obtain ⟨K1, hK1⟩ := hbs_fin
    refine ⟨K1 + 1 / τ, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hshift u hu).trans (add_le_add (hK1 ⟨u, hu, rfl⟩) le_rfl)
  have hbs0 : 0 ≤ bStar τ g1s := bStar_nonneg hτ hbs_fin fun u _ => hg1s0 u
  have hb10 : 0 ≤ bStar τ g1 := bStar_nonneg hτ hb1_fin fun u _ => hg10 u
  have hb20 : 0 ≤ bStar τ g2 := bStar_nonneg hτ hb2_fin fun u _ => hg20 u
  have hb30 : 0 ≤ bStar τ g3 := bStar_nonneg hτ hb3_fin fun u _ => hg30 u
  have hn1 : ∀ v ∈ Icc (0 : ℝ) τ, g1 v ≤ bStar τ g1 * (τ - v) := fun v hv =>
    le_bStar_mul hb1_fin hg1τ hv
  have hn2 : ∀ v ∈ Icc (0 : ℝ) τ, g2 v ≤ bStar τ g2 * (τ - v) := fun v hv =>
    le_bStar_mul hb2_fin hg2τ hv
  have hn3 : ∀ v ∈ Icc (0 : ℝ) τ, g3 v ≤ bStar τ g3 * (τ - v) := fun v hv =>
    le_bStar_mul hb3_fin hg3τ hv
  have hτv : ∀ v ∈ Icc (0 : ℝ) τ, 0 ≤ τ - v ∧ τ - v ≤ 1 := fun v hv =>
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have h1a' : bStar τ g1s ≤ |lam| * M * bStar τ g1 / (s - δ) :=
    bStar_le hτ (sup_step_ref (s := s) (δ := δ) (lam := lam) (M := M) hτ hτ1 hδ hM0 hb10
      (X := g1s) (R := g1) hn1 hX1)
  have h1b : bStar τ g1 ≤ bStar τ g1s + 1 / τ :=
    bStar_le hτ fun u hu => (hshift u hu).trans (add_le_add (le_csSup hbs_fin ⟨u, hu, rfl⟩) le_rfl)
  have hR2 : ∀ v ∈ Icc (0 : ℝ) τ, g2 v + g1 v ^ 2 ≤ (bStar τ g2 + bStar τ g1 ^ 2) * (τ - v) :=
    fun v hv => comb_R2 (hg10 v) (hn1 v hv) (hn2 v hv) (hτv v hv).1 (hτv v hv).2
  have h2' : bStar τ g2 ≤ |lam| * M * (bStar τ g2 + bStar τ g1 ^ 2) / (s - δ) :=
    bStar_le hτ (sup_step_ref (s := s) (δ := δ) (lam := lam) (M := M) hτ hτ1 hδ hM0
      (add_nonneg hb20 (sq_nonneg _)) (X := g2) (R := fun v => g2 v + g1 v ^ 2) hR2 hX2)
  have hR3 : ∀ v ∈ Icc (0 : ℝ) τ, g3 v + 3 * (g2 v * g1 v) + g1 v ^ 3 ≤
      (bStar τ g3 + 3 * (bStar τ g2 * bStar τ g1) + bStar τ g1 ^ 3) * (τ - v) :=
    fun v hv => comb_R3 (hg10 v) hb20 hb10 (hn1 v hv) (hn2 v hv) (hn3 v hv) (hτv v hv).1 (hτv v hv).2
  have h3' : bStar τ g3 ≤ |lam| * M * (bStar τ g3 + 3 * (bStar τ g2 * bStar τ g1) + bStar τ g1 ^ 3) /
      (s - δ) :=
    bStar_le hτ (sup_step_ref (s := s) (δ := δ) (lam := lam) (M := M) hτ hτ1 hδ hM0
      (add_nonneg (add_nonneg hb30 (mul_nonneg (by norm_num) (mul_nonneg hb20 hb10)))
        (pow_nonneg hb10 3)) (X := g3) (R := fun v => g3 v + 3 * (g2 v * g1 v) + g1 v ^ 3) hR3 hX3)
  have hε0 : 0 ≤ |lam| * M / (s - δ) := div_nonneg (mul_nonneg (abs_nonneg _) hM0) hsδ.le
  have heq : 3 * |lam| * M / (s - δ) = 3 * (|lam| * M / (s - δ)) := by ring
  have hmul : ∀ c : ℝ, |lam| * M * c / (s - δ) = |lam| * M / (s - δ) * c := fun c => by ring
  rw [hmul] at h1a' h2' h3'
  obtain ⟨r1, r2, r3, r4⟩ := assemble_real hε0 hbs0 hb10 hb20 hb30 hτ h1a' h1b h2' h3'
  rw [heq]
  exact ⟨hbs_fin, hb1_fin, hb2_fin, hb3_fin, r1, r2, h1b, r3, r4⟩

/-- Successive absorption (source l.7417-7426), explicit constants.  `e = 3|λ|M/(s-δ)`; here `e ≤ 1/2`, `1/2 ≤ τ`.
`bs` is the shifted `b_1^*`, `b1` the source's `b_1^*`. Conclusions: `τ bs ≤ 2 e` and `b2 + b3 ≤ 288 e`. -/
theorem absorb_real {e τ bs b1 b2 b3 : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 2) (hτ : 1 / 2 ≤ τ)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (h1a : bs ≤ e * b1) (h1b : b1 ≤ bs + 1 / τ) (h2 : b2 ≤ e * (b2 + b1 ^ 2))
    (h3 : b3 ≤ e * (b3 + b1 ^ 3 + b1 * b2)) :
    τ * bs ≤ 2 * e ∧ b2 + b3 ≤ 288 * e := by
  have hτ0 : 0 < τ := by linarith
  have hb1' : b1 ≤ e * b1 + 1 / τ := h1b.trans (by linarith)
  have hτb1 : τ * b1 ≤ 2 := by
    have h : τ * b1 ≤ e * (τ * b1) + 1 := by
      have := mul_le_mul_of_nonneg_left hb1' hτ0.le
      calc τ * b1 ≤ τ * (e * b1 + 1 / τ) := this
        _ = e * (τ * b1) + 1 := by field_simp
    nlinarith [mul_nonneg hτ0.le hb1]
  have hb1_4 : b1 ≤ 4 := by nlinarith [mul_le_mul_of_nonneg_right hτ hb1]
  refine ⟨?_, ?_⟩
  · calc τ * bs ≤ τ * (e * b1) := mul_le_mul_of_nonneg_left h1a hτ0.le
      _ = e * (τ * b1) := by ring
      _ ≤ e * 2 := mul_le_mul_of_nonneg_left hτb1 he0
      _ = 2 * e := by ring
  · have hb1sq : b1 ^ 2 ≤ 16 := by nlinarith
    have hb1cu : b1 ^ 3 ≤ 64 := by nlinarith [mul_nonneg hb1 hb1]
    have hb2' : b2 ≤ 32 * e := by
      have : b2 ≤ 2 * e * b1 ^ 2 := by nlinarith [mul_nonneg he0 (sq_nonneg b1)]
      nlinarith [mul_nonneg he0 (sq_nonneg b1)]
    have hb3' : b3 ≤ 256 * e := by
      have hinner : b1 ^ 3 + b1 * b2 ≤ 128 := by nlinarith [mul_nonneg hb1 hb2]
      have : b3 ≤ 2 * e * (b1 ^ 3 + b1 * b2) := by
        nlinarith [mul_nonneg he0 (add_nonneg (pow_nonneg hb1 3) (mul_nonneg hb1 hb2))]
      nlinarith [mul_nonneg he0 (add_nonneg (pow_nonneg hb1 3) (mul_nonneg hb1 hb2))]
    linarith

end KineticRiesz.Impl.LaneY.Packet

end
