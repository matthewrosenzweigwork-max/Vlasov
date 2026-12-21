module

public import KineticRiesz.Impl.LaneD.FivTideAcc

/-!
# th:failure (iv), node Fiv5 5e-TIDE, step G2a: the pointwise acceleration comparison (source l.6598-6614)

At one time, for the first variation `V` along a collision-free configuration `X` of `N` particles (`c = λ/N`):
the half-difference acceleration of pair `p₀, p₁` differs from the tidal leading term `-(2c) D²K₀(D)[ξ, y]`
by at most `M ‖u‖ + η` (`u` = position half difference of `V`), where `M` bounds the internal coefficient
(barrier of [CHART-VAR] (3)), and `η` collects the tidal Taylor error (eq:tide via `tide_pair`) and the remainder
of the other groups (E1 of [CHART-VAR] (4) plus separation `s`).
Also `norm_tideVec_le`: `‖D²K₀(x)[w, ξ]‖ ≤ 14 ‖w‖ ‖ξ‖ / ‖x‖³`.
UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement. Author D; reviewer B.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneD.Fiv5

open Set Filter MeasureTheory KineticRiesz KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.FailEnt

section Lin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_tideVec_le {x : E} (hx : x ≠ 0) (w ξ : E) :
    ‖tideVec x w ξ‖ ≤ 14 * ‖w‖ * ‖ξ‖ / ‖x‖ ^ 3 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  set r := ‖x‖ with hrdef
  have hA := abs_real_inner_le_norm x w
  have hB := abs_real_inner_le_norm w ξ
  have hC := abs_real_inner_le_norm x ξ
  set A := |inner ℝ x w| with hAdef
  set B := |inner ℝ w ξ| with hBdef
  set C := |inner ℝ x ξ| with hCdef
  have hA0 : 0 ≤ A := abs_nonneg _
  have hB0 : 0 ≤ B := abs_nonneg _
  have hC0 : 0 ≤ C := abs_nonneg _
  have hW := norm_nonneg w
  have hX := norm_nonneg ξ
  unfold tideVec
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have hr4 : (0 : ℝ) < (r ^ 2) ^ 2 := by positivity
  have hr6 : (0 : ℝ) < (r ^ 2) ^ 3 := by positivity
  have e1 : |-(2 * inner ℝ x w) / (r ^ 2) ^ 2| = 2 * A / r ^ 4 := by
    rw [abs_div, abs_neg, abs_mul, abs_two, abs_of_pos hr4, hAdef]; ring
  have e3 : |-(2 * inner ℝ x ξ) / (r ^ 2) ^ 2| = 2 * C / r ^ 4 := by
    rw [abs_div, abs_neg, abs_mul, abs_two, abs_of_pos hr4, hCdef]; ring
  have e2 : |-(2 * inner ℝ w ξ) / (r ^ 2) ^ 2 + 8 * inner ℝ x ξ * inner ℝ x w / (r ^ 2) ^ 3| ≤
      2 * B / r ^ 4 + 8 * C * A / r ^ 6 := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_neg, abs_mul, abs_two, abs_of_pos hr4, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hr6, hAdef, hBdef, hCdef]
    ring
  rw [e1, e3]
  have key : 2 * A / r ^ 4 * ‖ξ‖ + (2 * B / r ^ 4 + 8 * C * A / r ^ 6) * r + 2 * C / r ^ 4 * ‖w‖ ≤
      14 * ‖w‖ * ‖ξ‖ / r ^ 3 := by
    have eq1 : 2 * A / r ^ 4 * ‖ξ‖ + (2 * B / r ^ 4 + 8 * C * A / r ^ 6) * r + 2 * C / r ^ 4 * ‖w‖ =
        (2 * A * ‖ξ‖ * r ^ 2 + 2 * B * r ^ 3 + 8 * C * A * r + 2 * C * ‖w‖ * r ^ 2) / r ^ 6 := by
      field_simp
      ring
    have eq2 : 14 * ‖w‖ * ‖ξ‖ / r ^ 3 = (14 * ‖w‖ * ‖ξ‖ * r ^ 3) / r ^ 6 := by
      field_simp
    rw [eq1, eq2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : 2 * A * ‖ξ‖ * r ^ 2 ≤ 2 * (r * ‖w‖) * ‖ξ‖ * r ^ 2 := by gcongr
    have h2 : 2 * B * r ^ 3 ≤ 2 * (‖w‖ * ‖ξ‖) * r ^ 3 := by gcongr
    have h3 : 8 * C * A * r ≤ 8 * (r * ‖ξ‖) * (r * ‖w‖) * r := by gcongr
    have h4 : 2 * C * ‖w‖ * r ^ 2 ≤ 2 * (r * ‖ξ‖) * ‖w‖ * r ^ 2 := by gcongr
    nlinarith
  calc 2 * A / r ^ 4 * ‖ξ‖ + |-(2 * inner ℝ w ξ) / (r ^ 2) ^ 2 + 8 * inner ℝ x ξ * inner ℝ x w / (r ^ 2) ^ 3| * r +
        2 * C / r ^ 4 * ‖w‖
      ≤ 2 * A / r ^ 4 * ‖ξ‖ + (2 * B / r ^ 4 + 8 * C * A / r ^ 6) * r + 2 * C / r ^ 4 * ‖w‖ := by
        gcongr
    _ ≤ 14 * ‖w‖ * ‖ξ‖ / r ^ 3 := key

end Lin

variable {d : ℕ}

/-- **Pointwise acceleration comparison** (5e-TIDE, G2a). -/
theorem accel_pt {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {X V V0 : Config d N} (hX : NoCollision X)
    (ξ D y : Pos d) {p₀ p₁ l₀ l₁ : Fin N} (h01 : p₀ ≠ p₁) (hl : l₀ ≠ l₁) (h00 : l₀ ≠ p₀) (h01' : l₀ ≠ p₁)
    (h10 : l₁ ≠ p₀) (h11 : l₁ ≠ p₁) {Ct δ R a1 a2 a3 e s Mt : ℝ} (hCt : 0 ≤ Ct) (hs : 0 < s)
    (htp : ∀ (c : ℝ) (D D₁ D₂ Y y ξ : Pos d), δ ≤ ‖D‖ → ‖D‖ ≤ R → ‖D₁ - D‖ ≤ δ / 4 →
      ‖D₂ - D‖ ≤ δ / 4 → ‖Y‖ ≤ δ / 4 →
      ‖(-(c / 2)) • ((dkZero (D₁ + Y) ξ - dkZero (D₁ - Y) ξ) + (dkZero (D₂ + Y) ξ - dkZero (D₂ - Y) ξ)) -
          (-(2 * c)) • tideVec D y ξ‖ ≤
        |c| * Ct * ((‖D₁ - D‖ + ‖D₂ - D‖) * ‖Y‖ + ‖Y‖ ^ 2 + ‖Y - y‖) * ‖ξ‖)
    (hD : δ ≤ ‖D‖) (hDR : ‖D‖ ≤ R)
    (ha1 : ‖(1 / 2 : ℝ) • ((X p₀).1 + (X p₁).1) - (X l₀).1 - D‖ ≤ a1)
    (ha1' : ‖(1 / 2 : ℝ) • ((X p₀).1 + (X p₁).1) - (X l₁).1 - D‖ ≤ a1) (ha1δ : a1 ≤ δ / 4)
    (ha2 : ‖(1 / 2 : ℝ) • ((X p₀).1 - (X p₁).1)‖ ≤ a2) (ha2δ : a2 ≤ δ / 4)
    (ha3 : ‖(1 / 2 : ℝ) • ((X p₀).1 - (X p₁).1) - y‖ ≤ a3)
    (hsep : ∀ j, j ≠ p₀ → j ≠ p₁ → s ≤ ‖(X p₀).1 - (X j).1‖ ∧ s ≤ ‖(X p₁).1 - (X j).1‖)
    (hV0 : ∀ j, (V0 j).1 = if j = l₀ ∨ j = l₁ then ξ else 0)
    (hE : ∀ j, ‖(V j).1 - (V0 j).1‖ ≤ e)
    (hM : ∀ u, 2 * ‖(lam / N) • fderiv ℝ (rieszForce 0) ((X p₀).1 - (X p₁).1) u‖ ≤ Mt * ‖u‖) :
    ‖(1 / 2 : ℝ) • ((fderiv ℝ (odeField 0 lam) X V p₀).2 - (fderiv ℝ (odeField 0 lam) X V p₁).2) -
        (-(2 * (lam / N))) • tideVec D y ξ‖ ≤
      Mt * ‖(1 / 2 : ℝ) • ((V p₀).1 - (V p₁).1)‖ +
        ((lam / N) * Ct * (2 * a1 * a2 + a2 ^ 2 + a3) * ‖ξ‖ + 6 * (lam / N) * N * e / s ^ 2) := by
  set c := lam / N with hc
  have hc0 : 0 ≤ c := by positivity
  rw [halfDiff_fderiv_odeField lam hX V ξ h01 hl h00 h01' h10 h11]
  set Y := (1 / 2 : ℝ) • ((X p₀).1 - (X p₁).1) with hY
  set D₁ := (1 / 2 : ℝ) • ((X p₀).1 + (X p₁).1) - (X l₀).1 with hD₁
  set D₂ := (1 / 2 : ℝ) • ((X p₀).1 + (X p₁).1) - (X l₁).1 with hD₂
  have q1 : (X p₀).1 - (X l₀).1 = D₁ + Y := by rw [hD₁, hY]; module
  have q2 : (X p₁).1 - (X l₀).1 = D₁ - Y := by rw [hD₁, hY]; module
  have q3 : (X p₀).1 - (X l₁).1 = D₂ + Y := by rw [hD₂, hY]; module
  have q4 : (X p₁).1 - (X l₁).1 = D₂ - Y := by rw [hD₂, hY]; module
  rw [q1, q2, q3, q4]
  set I := (2 * c) • dkZero ((X p₀).1 - (X p₁).1) ((1 / 2 : ℝ) • ((V p₀).1 - (V p₁).1)) with hI
  set Tt := (-(c / 2)) • ((dkZero (D₁ + Y) ξ - dkZero (D₁ - Y) ξ) + (dkZero (D₂ + Y) ξ - dkZero (D₂ - Y) ξ))
    with hTt
  set T := Finset.univ.filter (fun j : Fin N => j ≠ p₀ ∧ j ≠ p₁) with hT
  set S := ∑ j ∈ T,
        (dkZero ((X p₀).1 - (X j).1) ((V p₀).1 - ((V j).1 - if j = l₀ ∨ j = l₁ then ξ else 0)) -
          dkZero ((X p₁).1 - (X j).1) ((V p₁).1 - ((V j).1 - if j = l₀ ∨ j = l₁ then ξ else 0))) with hS
  have hsplit : I + Tt + (c / 2) • S - (-(2 * c)) • tideVec D y ξ =
      I + (Tt - (-(2 * c)) • tideVec D y ξ) + (c / 2) • S := by abel
  rw [hsplit]
  -- internal term
  have hXne : (X p₀).1 - (X p₁).1 ≠ 0 := sub_ne_zero.2 (hX p₀ p₁ h01)
  have hIb : ‖I‖ ≤ Mt * ‖(1 / 2 : ℝ) • ((V p₀).1 - (V p₁).1)‖ := by
    have h := hM ((1 / 2 : ℝ) • ((V p₀).1 - (V p₁).1))
    rw [fderiv_rieszForce_zero_apply hXne] at h
    rw [hI, show (2 * c) • dkZero ((X p₀).1 - (X p₁).1) ((1 / 2 : ℝ) • ((V p₀).1 - (V p₁).1)) =
      (2 : ℝ) • (c • dkZero ((X p₀).1 - (X p₁).1) ((1 / 2 : ℝ) • ((V p₀).1 - (V p₁).1))) by
        rw [smul_smul], norm_smul, Real.norm_two]
    exact h
  -- tide term
  have hTb : ‖Tt - (-(2 * c)) • tideVec D y ξ‖ ≤ c * Ct * (2 * a1 * a2 + a2 ^ 2 + a3) * ‖ξ‖ := by
    have h := htp c D D₁ D₂ Y y ξ hD hDR (ha1.trans ha1δ) (ha1'.trans ha1δ) (ha2.trans ha2δ)
    rw [abs_of_nonneg hc0] at h
    refine h.trans ?_
    have hY0 := norm_nonneg Y
    have hYy0 := norm_nonneg (Y - y)
    have h1 := norm_nonneg (D₁ - D)
    have h2 := norm_nonneg (D₂ - D)
    have hb : (‖D₁ - D‖ + ‖D₂ - D‖) * ‖Y‖ + ‖Y‖ ^ 2 + ‖Y - y‖ ≤ 2 * a1 * a2 + a2 ^ 2 + a3 := by
      have : (‖D₁ - D‖ + ‖D₂ - D‖) * ‖Y‖ ≤ (a1 + a1) * a2 :=
        mul_le_mul (add_le_add ha1 ha1') ha2 hY0 (by linarith [h1.trans ha1])
      have : ‖Y‖ ^ 2 ≤ a2 ^ 2 := by gcongr
      nlinarith
    have hcC : 0 ≤ c * Ct := mul_nonneg hc0 hCt
    have := mul_le_mul_of_nonneg_left hb hcC
    have hξ := norm_nonneg ξ
    nlinarith
  -- remainder
  have he0 : 0 ≤ e := (norm_nonneg _).trans (hE p₀)
  have hp0 : (V0 p₀).1 = 0 := by rw [hV0]; simp [Ne.symm h00, Ne.symm h10]
  have hp1 : (V0 p₁).1 = 0 := by rw [hV0]; simp [Ne.symm h01', Ne.symm h11]
  have hterm : ∀ j ∈ T,
      ‖dkZero ((X p₀).1 - (X j).1) ((V p₀).1 - ((V j).1 - if j = l₀ ∨ j = l₁ then ξ else 0)) -
          dkZero ((X p₁).1 - (X j).1) ((V p₁).1 - ((V j).1 - if j = l₀ ∨ j = l₁ then ξ else 0))‖ ≤
        12 * e / s ^ 2 := by
    intro j hj
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨hs0, hs1⟩ := hsep j hj.1 hj.2
    have hne0 : (X p₀).1 - (X j).1 ≠ 0 := by
      intro h; rw [h, norm_zero] at hs0; linarith
    have hne1 : (X p₁).1 - (X j).1 ≠ 0 := by
      intro h; rw [h, norm_zero] at hs1; linarith
    have hite : (if j = l₀ ∨ j = l₁ then ξ else 0) = (V0 j).1 := (hV0 j).symm
    rw [hite]
    have hu0 : ‖(V p₀).1 - ((V j).1 - (V0 j).1)‖ ≤ 2 * e := by
      have : (V p₀).1 - ((V j).1 - (V0 j).1) = ((V p₀).1 - (V0 p₀).1) - ((V j).1 - (V0 j).1) := by
        rw [hp0, sub_zero]
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      linarith [hE p₀, hE j]
    have hu1 : ‖(V p₁).1 - ((V j).1 - (V0 j).1)‖ ≤ 2 * e := by
      have : (V p₁).1 - ((V j).1 - (V0 j).1) = ((V p₁).1 - (V0 p₁).1) - ((V j).1 - (V0 j).1) := by
        rw [hp1, sub_zero]
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      linarith [hE p₁, hE j]
    have k0 := norm_dkZero_le hne0 ((V p₀).1 - ((V j).1 - (V0 j).1))
    have k1 := norm_dkZero_le hne1 ((V p₁).1 - ((V j).1 - (V0 j).1))
    have hss : s ^ 2 ≤ ‖(X p₀).1 - (X j).1‖ ^ 2 := by gcongr
    have hss' : s ^ 2 ≤ ‖(X p₁).1 - (X j).1‖ ^ 2 := by gcongr
    have b0 : 3 * ‖(V p₀).1 - ((V j).1 - (V0 j).1)‖ / ‖(X p₀).1 - (X j).1‖ ^ 2 ≤ 3 * (2 * e) / s ^ 2 := by
      apply div_le_div₀ (by positivity) (by linarith) (by positivity) hss
    have b1 : 3 * ‖(V p₁).1 - ((V j).1 - (V0 j).1)‖ / ‖(X p₁).1 - (X j).1‖ ^ 2 ≤ 3 * (2 * e) / s ^ 2 := by
      apply div_le_div₀ (by positivity) (by linarith) (by positivity) hss'
    refine (norm_sub_le _ _).trans ?_
    have : 3 * (2 * e) / s ^ 2 + 3 * (2 * e) / s ^ 2 = 12 * e / s ^ 2 := by ring
    linarith
  have hSb : ‖(c / 2) • S‖ ≤ 6 * c * N * e / s ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖S‖ ≤ T.card * (12 * e / s ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      have := Finset.sum_le_sum hterm
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have h2 : (T.card : ℝ) ≤ N := by
      have : T.card ≤ N := by
        refine (Finset.card_filter_le _ _).trans ?_
        simp
      exact_mod_cast this
    have h3 : ‖S‖ ≤ N * (12 * e / s ^ 2) := h1.trans (by gcongr)
    calc c / 2 * ‖S‖ ≤ c / 2 * (N * (12 * e / s ^ 2)) := by gcongr
      _ = 6 * c * N * e / s ^ 2 := by ring
  calc ‖I + (Tt - (-(2 * c)) • tideVec D y ξ) + (c / 2) • S‖
      ≤ ‖I‖ + ‖Tt - (-(2 * c)) • tideVec D y ξ‖ + ‖(c / 2) • S‖ := norm_add₃_le
    _ ≤ Mt * ‖(1 / 2 : ℝ) • ((V p₀).1 - (V p₁).1)‖ + c * Ct * (2 * a1 * a2 + a2 ^ 2 + a3) * ‖ξ‖ +
        6 * c * N * e / s ^ 2 := by gcongr
    _ = _ := by ring

end KineticRiesz.Impl.LaneD.Fiv5
