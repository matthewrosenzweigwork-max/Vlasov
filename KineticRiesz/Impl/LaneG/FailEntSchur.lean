module

public import KineticRiesz.Impl.LaneG.FailEntTide

/-!
# th:failure (iv), node Fiv5f (part 2): Schur elimination for the `s = 0` pair marginal

Source: sec:logpair, l.6666-6690.  With `A`, `B₁` the derivatives of the preceding outputs in
the first inputs and in `C_l`, and `R₁` the derivative of `R = Y(h) - G(Y'(h))` in the first
inputs, "eliminating the first columns leaves
`∂_{C_l}R - R₁A⁻¹B₁ = ∂_{C_l}Y(h) - DG(Y'(h)) ∂_{C_l}Y'(h) + O(...)
  = (2λh³/3N) D²K₀(D)[·,w] + o_δ(h³/N)`", and the leading matrix has a uniform lower bound on
its smallest singular value on eq:anglelog (`|D| > δ`, `|D·w| > δ`, `|D|` bounded above).
Consequently the output map has inverse derivative bounded (l.6692-6693).

Abstract (linear-algebra) form proved here:
* `schur_compl_apply`, `schur_lower_bound`, `schur_lower_bound_prod`: block elimination; a left
  inverse of `A` and a lower bound `τ‖v‖ ≤ ‖(S - R A⁻¹ B) v‖` for the Schur complement give a
  lower bound for the block map `(u, v) ↦ (Au + Bv, Ru + Sv)` with constant `schurConst`.
* `lower_of_opNorm_sub_le`: a lower bound survives an operator-norm perturbation.
* `tideCLM`, `tideCLM_apply`, `norm_tideVec_le`, `opNorm_tideCLM_le`: `D²K₀(x)[·,w]` as a
  continuous linear map, with `‖D²K₀(x)[·,w]‖ ≤ 14|w|/|x|³`.
* `norm_tideVec_ge_anglelog`: `2δ/ρ⁴ |ξ| ≤ |D²K₀(x)[ξ,w]|` on eq:anglelog with `|x| ≤ ρ`.
* `schur_leading`: `∂Y(h) - DG ∂Y'(h) = (2h³/3) L + error` from `∂Y(h) ≈ -(h³/3)L`,
  `∂Y'(h) ≈ -h²L`, `DG ≈ h I` (the `w/6`, `w/2` limits and eq:Glog).
* `schur_tide_lower`: the assembled elimination bound, with `L = c • D²K₀(D)[·,w]`
  (`c = λ/N` in the source).

UNCONDITIONAL. Proof-internal helpers for th:failure (Fiv5); no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open ContinuousLinearMap
open scoped RealInnerProductSpace

section Schur

variable {U V X Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Schur complement identity: `(S - R A⁻¹ B) v = q - R A⁻¹ p` for
`(p, q) = (Au + Bv, Ru + Sv)`. -/
theorem schur_compl_apply (A : U →L[ℝ] X) (B : V →L[ℝ] X) (R : U →L[ℝ] Y) (S : V →L[ℝ] Y)
    (Ainv : X →L[ℝ] U) (hleft : ∀ u, Ainv (A u) = u) (u : U) (v : V) :
    (S - R.comp (Ainv.comp B)) v = (R u + S v) - R (Ainv (A u + B v)) := by
  simp only [sub_apply, comp_apply, map_add, hleft]
  abel

/-- The constant of the block elimination bound. -/
@[expose] def schurConst (a b r τ : ℝ) : ℝ := a + (1 + a * b) * (1 + r * a) / τ

theorem schurConst_nonneg {a b r τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hτ : 0 < τ) :
    0 ≤ schurConst a b r τ := by
  unfold schurConst
  positivity

/-- Block elimination: lower bound for `(u, v) ↦ (Au + Bv, Ru + Sv)` from a left inverse of `A`
and a lower bound for the Schur complement `S - R A⁻¹ B`. -/
theorem schur_lower_bound (A : U →L[ℝ] X) (B : V →L[ℝ] X) (R : U →L[ℝ] Y) (S : V →L[ℝ] Y)
    (Ainv : X →L[ℝ] U) (hleft : ∀ u, Ainv (A u) = u) {τ : ℝ} (hτ : 0 < τ)
    (hT : ∀ v, τ * ‖v‖ ≤ ‖(S - R.comp (Ainv.comp B)) v‖) (u : U) (v : V) :
    ‖u‖ + ‖v‖ ≤ schurConst ‖Ainv‖ ‖B‖ ‖R‖ τ * (‖A u + B v‖ + ‖R u + S v‖) := by
  set p := A u + B v with hp
  set q := R u + S v with hq
  have ha := norm_nonneg Ainv
  have hb := norm_nonneg B
  have hr := norm_nonneg R
  have hpn := norm_nonneg p
  have hqn := norm_nonneg q
  have hv : τ * ‖v‖ ≤ ‖q‖ + ‖R‖ * ‖Ainv‖ * ‖p‖ := by
    have h1 := hT v
    rw [schur_compl_apply A B R S Ainv hleft u v] at h1
    have h2 : ‖R (Ainv p)‖ ≤ ‖R‖ * ‖Ainv‖ * ‖p‖ := by
      calc ‖R (Ainv p)‖ ≤ ‖R‖ * ‖Ainv p‖ := R.le_opNorm _
        _ ≤ ‖R‖ * (‖Ainv‖ * ‖p‖) := by gcongr; exact Ainv.le_opNorm _
        _ = _ := by ring
    calc τ * ‖v‖ ≤ ‖q - R (Ainv p)‖ := h1
      _ ≤ ‖q‖ + ‖R (Ainv p)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hu : ‖u‖ ≤ ‖Ainv‖ * ‖p‖ + ‖Ainv‖ * ‖B‖ * ‖v‖ := by
    have hue : u = Ainv (p - B v) := by
      rw [hp, add_sub_cancel_right, hleft]
    have hpb : ‖p - B v‖ ≤ ‖p‖ + ‖B‖ * ‖v‖ :=
      (norm_sub_le _ _).trans (by gcongr; exact B.le_opNorm _)
    calc ‖u‖ = ‖Ainv (p - B v)‖ := by rw [← hue]
      _ ≤ ‖Ainv‖ * ‖p - B v‖ := Ainv.le_opNorm _
      _ ≤ ‖Ainv‖ * (‖p‖ + ‖B‖ * ‖v‖) := by gcongr
      _ = _ := by ring
  have hvle : ‖v‖ ≤ (1 + ‖R‖ * ‖Ainv‖) * (‖p‖ + ‖q‖) / τ := by
    rw [le_div_iff₀ hτ]
    have : 0 ≤ ‖R‖ * ‖Ainv‖ * ‖q‖ := by positivity
    nlinarith
  have hab : 0 ≤ 1 + ‖Ainv‖ * ‖B‖ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hvle hab
  have haq : 0 ≤ ‖Ainv‖ * ‖q‖ := by positivity
  calc ‖u‖ + ‖v‖ ≤ ‖Ainv‖ * (‖p‖ + ‖q‖) +
        (1 + ‖Ainv‖ * ‖B‖) * ((1 + ‖R‖ * ‖Ainv‖) * (‖p‖ + ‖q‖) / τ) := by nlinarith
    _ = schurConst ‖Ainv‖ ‖B‖ ‖R‖ τ * (‖p‖ + ‖q‖) := by unfold schurConst; ring

/-- Block elimination, product form: `‖z‖ ≤ 2 · schurConst · ‖M z‖` for the block map `M`. -/
theorem schur_lower_bound_prod (A : U →L[ℝ] X) (B : V →L[ℝ] X) (R : U →L[ℝ] Y)
    (S : V →L[ℝ] Y) (Ainv : X →L[ℝ] U) (hleft : ∀ u, Ainv (A u) = u) {τ : ℝ} (hτ : 0 < τ)
    (hT : ∀ v, τ * ‖v‖ ≤ ‖(S - R.comp (Ainv.comp B)) v‖)
    (M : U × V →L[ℝ] X × Y) (hM : ∀ u v, M (u, v) = (A u + B v, R u + S v)) (z : U × V) :
    ‖z‖ ≤ 2 * schurConst ‖Ainv‖ ‖B‖ ‖R‖ τ * ‖M z‖ := by
  obtain ⟨u, v⟩ := z
  have key := schur_lower_bound A B R S Ainv hleft hτ hT u v
  have hK := schurConst_nonneg (norm_nonneg Ainv) (norm_nonneg B) (norm_nonneg R) hτ
  have h1 : ‖A u + B v‖ ≤ ‖M (u, v)‖ := by
    have := norm_fst_le (M (u, v)); rw [hM] at this ⊢; exact this
  have h2 : ‖R u + S v‖ ≤ ‖M (u, v)‖ := by
    have := norm_snd_le (M (u, v)); rw [hM] at this ⊢; exact this
  have hz : ‖(u, v)‖ ≤ ‖u‖ + ‖v‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h3 : schurConst ‖Ainv‖ ‖B‖ ‖R‖ τ * (‖A u + B v‖ + ‖R u + S v‖) ≤
      schurConst ‖Ainv‖ ‖B‖ ‖R‖ τ * (2 * ‖M (u, v)‖) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  linarith

/-- A lower bound survives a perturbation that is small in operator norm. -/
theorem lower_of_opNorm_sub_le (T L : V →L[ℝ] Y) {ℓ ε : ℝ} (hL : ∀ v, ℓ * ‖v‖ ≤ ‖L v‖)
    (hTL : ‖T - L‖ ≤ ε) (v : V) : (ℓ - ε) * ‖v‖ ≤ ‖T v‖ := by
  have h1 : ‖L v‖ ≤ ‖T v‖ + ‖(T - L) v‖ := by
    calc ‖L v‖ = ‖T v - (T - L) v‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  have h2 : ‖(T - L) v‖ ≤ ε * ‖v‖ :=
    ((T - L).le_opNorm v).trans (mul_le_mul_of_nonneg_right hTL (norm_nonneg v))
  nlinarith [hL v]

/-- Leading term of the eliminated row: from `∂Y(h) ≈ -(h³/3)L`, `∂Y'(h) ≈ -h²L` and
`DG ≈ h I` (eq:Glog), `∂Y(h) - DG ∂Y'(h) ≈ (2h³/3) L` (l.6676-6680). -/
theorem schur_leading (P Q : V →L[ℝ] Y) (G' : Y →L[ℝ] Y) (L : V →L[ℝ] Y) {h e₁ e₂ e₃ : ℝ}
    (hP : ‖P + (h ^ 3 / 3) • L‖ ≤ e₁) (hQ : ‖Q + h ^ 2 • L‖ ≤ e₂)
    (hG : ‖G' - h • ContinuousLinearMap.id ℝ Y‖ ≤ h * e₃) :
    ‖(P - G'.comp Q) - (2 * h ^ 3 / 3) • L‖ ≤ e₁ + ‖G'‖ * e₂ + h ^ 3 * e₃ * ‖L‖ := by
  have hid : (P - G'.comp Q) - (2 * h ^ 3 / 3) • L =
      (P + (h ^ 3 / 3) • L) - G'.comp (Q + h ^ 2 • L) +
        h ^ 2 • (G' - h • ContinuousLinearMap.id ℝ Y).comp L := by
    ext ξ
    simp only [sub_apply, add_apply, smul_apply, comp_apply, id_apply, map_add, map_smul]
    module
  rw [hid]
  have hA : ‖G'.comp (Q + h ^ 2 • L)‖ ≤ ‖G'‖ * e₂ :=
    (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
  have hB : ‖h ^ 2 • (G' - h • ContinuousLinearMap.id ℝ Y).comp L‖ ≤ h ^ 3 * e₃ * ‖L‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc h ^ 2 * ‖(G' - h • ContinuousLinearMap.id ℝ Y).comp L‖
        ≤ h ^ 2 * (‖G' - h • ContinuousLinearMap.id ℝ Y‖ * ‖L‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (by positivity)
      _ ≤ h ^ 2 * (h * e₃ * ‖L‖) := by gcongr
      _ = _ := by ring
  calc ‖(P + (h ^ 3 / 3) • L) - G'.comp (Q + h ^ 2 • L) +
        h ^ 2 • (G' - h • ContinuousLinearMap.id ℝ Y).comp L‖
      ≤ ‖(P + (h ^ 3 / 3) • L) - G'.comp (Q + h ^ 2 • L)‖ +
          ‖h ^ 2 • (G' - h • ContinuousLinearMap.id ℝ Y).comp L‖ := norm_add_le _ _
    _ ≤ (‖P + (h ^ 3 / 3) • L‖ + ‖G'.comp (Q + h ^ 2 • L)‖) +
          ‖h ^ 2 • (G' - h • ContinuousLinearMap.id ℝ Y).comp L‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ _ := by linarith

end Schur

section Tide

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `D²K₀(x)[·, w]` as a continuous linear map. -/
@[expose] def tideCLM (x w : E) : E →L[ℝ] E :=
  (-(2 * ⟪x, w⟫) / (‖x‖ ^ 2) ^ 2) • ContinuousLinearMap.id ℝ E +
    ((-(2 : ℝ) / (‖x‖ ^ 2) ^ 2) • innerSL ℝ w +
      (8 * ⟪x, w⟫ / (‖x‖ ^ 2) ^ 3) • innerSL ℝ x).smulRight x +
    ((-(2 : ℝ) / (‖x‖ ^ 2) ^ 2) • innerSL ℝ x).smulRight w

theorem tideCLM_apply (x w ξ : E) : tideCLM x w ξ = tideVec x w ξ := by
  simp only [tideCLM, tideVec, add_apply, smul_apply, id_apply, smulRight_apply,
    innerSL_apply_apply, smul_eq_mul]
  match_scalars <;> ring

/-- `|D²K₀(x)[ξ,w]| ≤ 14|w||ξ|/|x|³`. -/
theorem norm_tideVec_le (x w ξ : E) (hx : x ≠ 0) :
    ‖tideVec x w ξ‖ ≤ 14 * ‖w‖ / ‖x‖ ^ 3 * ‖ξ‖ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set n := ‖x‖ with hn_def
  have hxw := abs_real_inner_le_norm x w
  have hwξ := abs_real_inner_le_norm w ξ
  have hxξ := abs_real_inner_le_norm x ξ
  have hW := norm_nonneg w
  have hS := norm_nonneg ξ
  have t1 : ‖(-(2 * ⟪x, w⟫) / (n ^ 2) ^ 2) • ξ‖ ≤ 2 * (n * ‖w‖) / (n ^ 2) ^ 2 * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (n ^ 2) ^ 2),
      abs_two]
    gcongr
  have t2 : ‖(-(2 * ⟪w, ξ⟫) / (n ^ 2) ^ 2 + 8 * ⟪x, ξ⟫ * ⟪x, w⟫ / (n ^ 2) ^ 3) • x‖ ≤
      (2 * (‖w‖ * ‖ξ‖) / (n ^ 2) ^ 2 + 8 * (n * ‖ξ‖) * (n * ‖w‖) / (n ^ 2) ^ 3) * n := by
    rw [norm_smul, Real.norm_eq_abs, ← hn_def]
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_neg, abs_mul, abs_mul, abs_mul, abs_two,
      abs_of_pos (by positivity : (0:ℝ) < (n ^ 2) ^ 2), abs_of_pos (by positivity : (0:ℝ) < (n ^ 2) ^ 3),
      abs_of_pos (by norm_num : (0:ℝ) < 8)]
    gcongr
  have t3 : ‖(-(2 * ⟪x, ξ⟫) / (n ^ 2) ^ 2) • w‖ ≤ 2 * (n * ‖ξ‖) / (n ^ 2) ^ 2 * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (n ^ 2) ^ 2),
      abs_two]
    gcongr
  have hsum : 2 * (n * ‖w‖) / (n ^ 2) ^ 2 * ‖ξ‖ +
      (2 * (‖w‖ * ‖ξ‖) / (n ^ 2) ^ 2 + 8 * (n * ‖ξ‖) * (n * ‖w‖) / (n ^ 2) ^ 3) * n +
      2 * (n * ‖ξ‖) / (n ^ 2) ^ 2 * ‖w‖ = 14 * ‖w‖ / n ^ 3 * ‖ξ‖ := by
    field_simp
    ring
  calc ‖tideVec x w ξ‖ ≤ ‖(-(2 * ⟪x, w⟫) / (n ^ 2) ^ 2) • ξ‖ +
        ‖(-(2 * ⟪w, ξ⟫) / (n ^ 2) ^ 2 + 8 * ⟪x, ξ⟫ * ⟪x, w⟫ / (n ^ 2) ^ 3) • x‖ +
        ‖(-(2 * ⟪x, ξ⟫) / (n ^ 2) ^ 2) • w‖ := by
        rw [tideVec, ← hn_def]
        exact norm_add₃_le
    _ ≤ _ := by linarith

theorem opNorm_tideCLM_le (x w : E) (hx : x ≠ 0) : ‖tideCLM x w‖ ≤ 14 * ‖w‖ / ‖x‖ ^ 3 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine opNorm_le_bound _ (by positivity) fun ξ => ?_
  rw [tideCLM_apply]
  exact norm_tideVec_le x w ξ hx

/-- The singular-value bound on eq:anglelog: `|x| > δ`, `|⟪x,w⟫| > δ`, `|x| ≤ ρ` give
`2δ/ρ⁴ |ξ| ≤ |D²K₀(x)[ξ,w]|` (l.6683-6690). -/
theorem norm_tideVec_ge_anglelog {x w : E} {δ ρ : ℝ} (hδ : 0 < δ) (hx : δ < ‖x‖)
    (hxρ : ‖x‖ ≤ ρ) (hxw : δ < |⟪x, w⟫|) (ξ : E) :
    2 * δ / ρ ^ 4 * ‖ξ‖ ≤ ‖tideVec x w ξ‖ := by
  have hn : 0 < ‖x‖ := hδ.trans hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 hn
  refine le_trans ?_ (norm_tideVec_ge x w ξ hx0)
  gcongr

/-- Fiv5f: the assembled elimination bound (l.6666-6693).  `A`, `B`: derivatives of the
preceding outputs in the first inputs and in `C_l` (`Ainv` a left inverse of `A`); `R`: the
derivative of the last output `Y(h) - G(Y'(h))` in the first inputs; `P`, `Q`: `∂_{C_l}Y(h)`,
`∂_{C_l}Y'(h)`; `G'`: `DG(Y'(h))`; leading matrix `L = c • D²K₀(D)[·, w]`.  If the total error is
at most half the leading lower bound, the block map has the stated lower bound. -/
theorem schur_tide_lower {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : U →L[ℝ] X) (B : E →L[ℝ] X) (R : U →L[ℝ] E) (Ainv : X →L[ℝ] U)
    (hleft : ∀ u, Ainv (A u) = u) (P Q G' : E →L[ℝ] E) {D w : E} {c h δ ρ e₁ e₂ e₃ : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hδ : 0 < δ) (hD : δ < ‖D‖) (hDρ : ‖D‖ ≤ ρ)
    (hDw : δ < |⟪D, w⟫|)
    (hP : ‖P + (h ^ 3 / 3) • (c • tideCLM D w)‖ ≤ e₁)
    (hQ : ‖Q + h ^ 2 • (c • tideCLM D w)‖ ≤ e₂)
    (hG : ‖G' - h • ContinuousLinearMap.id ℝ E‖ ≤ h * e₃)
    (hsmall : e₁ + ‖G'‖ * e₂ + h ^ 3 * e₃ * ‖c • tideCLM D w‖ + ‖R‖ * ‖Ainv‖ * ‖B‖ ≤
      2 / 3 * h ^ 3 * c * δ / ρ ^ 4) (u : U) (v : E) :
    ‖u‖ + ‖v‖ ≤ schurConst ‖Ainv‖ ‖B‖ ‖R‖ (2 / 3 * h ^ 3 * c * δ / ρ ^ 4) *
      (‖A u + B v‖ + ‖R u + (P - G'.comp Q) v‖) := by
  have hρ : 0 < ρ := (hδ.trans hD).trans_le hDρ
  set L := c • tideCLM D w with hL
  set S := P - G'.comp Q with hS
  have hlead : ∀ ξ, 4 / 3 * h ^ 3 * c * δ / ρ ^ 4 * ‖ξ‖ ≤ ‖((2 * h ^ 3 / 3) • L) ξ‖ := by
    intro ξ
    rw [smul_apply, hL, smul_apply, tideCLM_apply, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos hc]
    have := norm_tideVec_ge_anglelog hδ hD hDρ hDw ξ
    calc 4 / 3 * h ^ 3 * c * δ / ρ ^ 4 * ‖ξ‖ = 2 * h ^ 3 / 3 * (c * (2 * δ / ρ ^ 4 * ‖ξ‖)) := by
          ring
      _ ≤ _ := by gcongr
  have hSL := schur_leading P Q G' L hP hQ hG
  have hRAB : ‖R.comp (Ainv.comp B)‖ ≤ ‖R‖ * ‖Ainv‖ * ‖B‖ := by
    calc ‖R.comp (Ainv.comp B)‖ ≤ ‖R‖ * ‖Ainv.comp B‖ := opNorm_comp_le _ _
      _ ≤ ‖R‖ * (‖Ainv‖ * ‖B‖) := by gcongr; exact opNorm_comp_le _ _
      _ = _ := by ring
  have hTL : ‖(S - R.comp (Ainv.comp B)) - (2 * h ^ 3 / 3) • L‖ ≤
      2 / 3 * h ^ 3 * c * δ / ρ ^ 4 := by
    have heq : (S - R.comp (Ainv.comp B)) - (2 * h ^ 3 / 3) • L =
        (S - (2 * h ^ 3 / 3) • L) - R.comp (Ainv.comp B) := by abel
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hT : ∀ v, 2 / 3 * h ^ 3 * c * δ / ρ ^ 4 * ‖v‖ ≤ ‖(S - R.comp (Ainv.comp B)) v‖ := by
    intro v
    have := lower_of_opNorm_sub_le _ _ hlead hTL v
    calc 2 / 3 * h ^ 3 * c * δ / ρ ^ 4 * ‖v‖ =
        (4 / 3 * h ^ 3 * c * δ / ρ ^ 4 - 2 / 3 * h ^ 3 * c * δ / ρ ^ 4) * ‖v‖ := by ring
      _ ≤ _ := this
  exact schur_lower_bound A B R S Ainv hleft (by positivity) hT u v

end Tide

end KineticRiesz.Impl.LaneG.FailEnt
