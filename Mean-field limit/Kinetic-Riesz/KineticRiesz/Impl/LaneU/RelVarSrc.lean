module

public import KineticRiesz.Impl.LaneG.FailFiv5VarE1
public import KineticRiesz.Impl.LaneG.FailFlowRelInst

/-!
# L5 (ChartRelVarP), file 2: pointwise bounds of the relative source (lane U)

* `extVar_rel_le`: the tidal part `c (extVar_{j₀} − extVar_{j₁})` of the differentiated relative equation is at most
  `λ (16 C r⁻³ Y S + 3 r⁻² |U_rel|)` when both members are `r` away from every other group, `|X_rel| ≤ Y ≤ r/2` and
  `|U_k| ≤ S` (mean value for `DK₀` on the segment, `dK_sub_le`).
* `intRel_le`: the internal cancellation `2c (DK(g_rel + e) − DK(g_rel)) ζ_rel ≤ 16 C c' N² ‖g_rel‖⁻² c |e|` for
  `|ζ_rel| ≤ c' N² |g_rel|` (eq:logcrude) and `|e| ≤ |g_rel|/2` (`cancel1_logcrude_le`).
* `pair_rel_twosided`: the staged 5d-3 `pair_rel_bound` on `[-h, h]` (velocity reversal for `t < 0`).
Author U.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneU.RelVar

open Set KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Perturb KineticRiesz.Impl.LaneG.FailEnt

variable {d : ℕ}

section Bounds

variable {C : ℝ} (hC0 : 0 ≤ C)
  (hC : ∀ y : Pos d, y ≠ 0 →
      ‖fderiv ℝ (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 2)⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 3)⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 4)⁻¹)
include hC0 hC

/-- One tidal term of the relative equation. -/
theorem tidal_term_le {r Y S : ℝ} (hr : 0 < r) {a1 xr u0 u1 u' : Pos d} (ha1 : r ≤ ‖a1‖) (hY : ‖xr‖ ≤ Y)
    (hYr : Y ≤ r / 2) (h0 : ‖u0‖ ≤ S) (h' : ‖u'‖ ≤ S) :
    ‖fderiv ℝ (rieszForce 0) (a1 + xr) (u0 - u') - fderiv ℝ (rieszForce 0) a1 (u1 - u')‖ ≤
      16 * C * (r ^ 3)⁻¹ * Y * S + 3 * (r ^ 2)⁻¹ * ‖u0 - u1‖ := by
  have ha0 : a1 ≠ 0 := norm_pos_iff.1 (hr.trans_le ha1)
  have he : ‖xr‖ ≤ ‖a1‖ / 2 := by linarith
  have hid : fderiv ℝ (rieszForce 0) (a1 + xr) (u0 - u') - fderiv ℝ (rieszForce 0) a1 (u1 - u') =
      (fderiv ℝ (rieszForce 0) (a1 + xr) - fderiv ℝ (rieszForce (d := d) 0) a1) (u0 - u') +
        fderiv ℝ (rieszForce 0) a1 (u0 - u1) := by
    simp only [sub_apply, map_sub]
    abel
  rw [hid]
  have hS : 0 ≤ S := (norm_nonneg _).trans h0
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans hY
  have h1 := cancel1_le hC0 hC ha0 he (u0 - u')
  have h2 := norm_fderiv_kZero_apply_le ha0 (u0 - u1)
  have hr3 : (‖a1‖ ^ 3)⁻¹ ≤ (r ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le ha1 3)
  have hr2 : (‖a1‖ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le ha1 2)
  have hu : ‖u0 - u'‖ ≤ 2 * S := (norm_sub_le _ _).trans (by linarith)
  refine (norm_add_le _ _).trans (add_le_add (h1.trans ?_) (h2.trans ?_))
  · calc 8 * C * (‖a1‖ ^ 3)⁻¹ * ‖xr‖ * ‖u0 - u'‖ ≤ 8 * C * (r ^ 3)⁻¹ * Y * (2 * S) := by gcongr
      _ = 16 * C * (r ^ 3)⁻¹ * Y * S := by ring
  · gcongr

/-- **Tidal part of the differentiated relative equation.** -/
theorem extVar_rel_le {n : ℕ} {lam r Y S : ℝ} (hlam : 0 ≤ lam) (hr : 0 < r) (X U : Config d (2 * n))
    (i : Fin n)
    (hsep : ∀ c : Fin 2, ∀ j', grpOf j' ≠ i → r ≤ ‖(X (finProdFinEquiv (c, i))).1 - (X j').1‖)
    (hY : ‖(X (finProdFinEquiv (0, i))).1 - (X (finProdFinEquiv (1, i))).1‖ ≤ Y) (hYr : Y ≤ r / 2)
    (hS : ∀ k, ‖(U k).1‖ ≤ S) :
    ‖(lam / ((2 * n : ℕ) : ℝ)) •
        (extVar 0 X U (finProdFinEquiv (0, i)) - extVar 0 X U (finProdFinEquiv (1, i)))‖ ≤
      lam * (16 * C * (r ^ 3)⁻¹ * Y * S +
        3 * (r ^ 2)⁻¹ * ‖(U (finProdFinEquiv (0, i))).1 - (U (finProdFinEquiv (1, i))).1‖) := by
  set j₀ : Fin (2 * n) := finProdFinEquiv (0, i)
  set j₁ : Fin (2 * n) := finProdFinEquiv (1, i)
  have hg0 : grpOf j₀ = i := grpOf_apply 0 i
  have hg1 : grpOf j₁ = i := grpOf_apply 1 i
  set B : ℝ := 16 * C * (r ^ 3)⁻¹ * Y * S + 3 * (r ^ 2)⁻¹ * ‖(U j₀).1 - (U j₁).1‖
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS j₀)
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans hY
  have hB : 0 ≤ B := by positivity
  have hdiff : extVar 0 X U j₀ - extVar 0 X U j₁ =
      ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ i),
        (fderiv ℝ (rieszForce 0) ((X j₀).1 - (X j').1) ((U j₀).1 - (U j').1) -
          fderiv ℝ (rieszForce 0) ((X j₁).1 - (X j').1) ((U j₁).1 - (U j').1)) := by
    unfold extVar
    rw [hg0, hg1, ← Finset.sum_sub_distrib]
  have hterm : ∀ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ i),
      ‖fderiv ℝ (rieszForce (d := d) 0) ((X j₀).1 - (X j').1) ((U j₀).1 - (U j').1) -
          fderiv ℝ (rieszForce 0) ((X j₁).1 - (X j').1) ((U j₁).1 - (U j').1)‖ ≤ B := by
    intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    have hx : (X j₀).1 - (X j').1 = ((X j₁).1 - (X j').1) + ((X j₀).1 - (X j₁).1) := by abel
    rw [hx]
    have := tidal_term_le hC0 hC hr (hsep 1 j' hj') hY hYr (hS j₀) (hS j') (u1 := (U j₁).1)
    have hu : (U j₀).1 - (U j').1 - ((U j₁).1 - (U j').1) = (U j₀).1 - (U j₁).1 := by abel
    simpa only [sub_sub_sub_cancel_right] using this
  have hc : 0 ≤ lam / ((2 * n : ℕ) : ℝ) := by positivity
  rw [hdiff, norm_smul, Real.norm_of_nonneg hc]
  have hcard : ((Finset.univ.filter (fun j' : Fin (2 * n) => grpOf j' ≠ i)).card : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  calc lam / ((2 * n : ℕ) : ℝ) * ‖∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ i),
        (fderiv ℝ (rieszForce (d := d) 0) ((X j₀).1 - (X j').1) ((U j₀).1 - (U j').1) -
          fderiv ℝ (rieszForce 0) ((X j₁).1 - (X j').1) ((U j₁).1 - (U j').1))‖
      ≤ lam / ((2 * n : ℕ) : ℝ) * ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ i), B := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ lam / ((2 * n : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
    _ ≤ lam * B := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; exact (Fin.elim0 (by simpa using i))
        have hN : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
        rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hN.ne']

/-- **Internal cancellation part of the relative source.** -/
theorem intRel_le {c' Nn : ℝ} {cN : ℝ} (hcN : 0 ≤ cN) {y e a : Pos d} (hy : y ≠ 0) (he : ‖e‖ ≤ ‖y‖ / 2)
    (ha : ‖a‖ ≤ c' * Nn ^ 2 * ‖y‖) :
    ‖(2 * cN) • (fderiv ℝ (rieszForce 0) (y + e) - fderiv ℝ (rieszForce (d := d) 0) y) a‖ ≤
      16 * C * c' * Nn ^ 2 * (cN * (‖y‖ ^ 2)⁻¹) * ‖e‖ := by
  have h := cancel1_logcrude_le hC0 hC hy he ha
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 2 * cN * ‖(fderiv ℝ (rieszForce 0) (y + e) - fderiv ℝ (rieszForce (d := d) 0) y) a‖
      ≤ 2 * cN * (8 * C * c' * Nn ^ 2 * (‖y‖ ^ 2)⁻¹ * ‖e‖) := by gcongr
    _ = 16 * C * c' * Nn ^ 2 * (cN * (‖y‖ ^ 2)⁻¹) * ‖e‖ := by ring

end Bounds

/-- **5d-3 two-sided**: `pair_rel_bound` on `[-h, h]`, reversed on `[-h, 0]`. -/
theorem pair_rel_twosided {n : ℕ} {lam h a r Y K τ ρmin : ℝ} (hlam : 0 < lam) (hh : 0 ≤ h) (hr : 0 < r)
    (hK : 0 ≤ K) (hτ : 0 < τ) (hρmin : 0 < ρmin) {x g : ℝ → Config d (2 * n)} (i : Fin n) {ρ : ℝ → ℝ}
    (hx : ∀ t ∈ Icc (-h) h, HasDerivWithinAt x (odeField 0 lam (x t)) (Icc (-h) h) t)
    (hg : ∀ t ∈ Icc (-h) h, HasDerivWithinAt g (intField 0 lam (g t)) (Icc (-h) h) t)
    (h0 : x 0 = g 0)
    (hρ : ∀ t ∈ Icc (-h) h, ρmin ≤ ρ t)
    (hρg : ∀ t ∈ Icc (-h) h, ρ t ≤ ‖(g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1‖)
    (hxg : ∀ t ∈ Icc (-h) h, ∀ j, ‖(x t j).1 - (g t j).1‖ ≤ a * t ^ 2)
    (hsmall : ∀ t ∈ Icc (-h) h, 4 * (a * t ^ 2) ≤ ρ t)
    (hsep : ∀ t ∈ Icc (-h) h, ∀ c : Fin 2, ∀ j', grpOf j' ≠ i →
      r ≤ ‖(x t (finProdFinEquiv (c, i))).1 - (x t j').1‖)
    (hY : ∀ t ∈ Icc (-h) h, ‖(x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1‖ ≤ Y)
    (hMt : ∀ t ∈ Icc (-h) h, t ^ 2 * Mint 0 lam 2 (2 * n) (ρ t) ≤
      1 / 4 + K * t ^ 2 * τ ^ 2 / (τ ^ 2 + t ^ 2) ^ 2) :
    ∀ t ∈ Icc (-h) h,
      ‖((x t (finProdFinEquiv (0, i))).1 - (x t (finProdFinEquiv (1, i))).1) -
          ((g t (finProdFinEquiv (0, i))).1 - (g t (finProdFinEquiv (1, i))).1)‖ ≤
        2 * (3 * lam * (r ^ 2)⁻¹ * Y) * Real.exp (K / 2) * t ^ 2 := by
  intro t ht
  have hpos : ∀ s ∈ Icc 0 h, s ∈ Icc (-h) h := fun s hs => ⟨by linarith [hs.1, hs.2], hs.2⟩
  have hneg : ∀ s ∈ Icc 0 h, -s ∈ Icc (-h) h := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩
  by_cases ht0 : 0 ≤ t
  · have hsub : Icc 0 h ⊆ Icc (-h) h := fun s hs => hpos s hs
    exact (pair_rel_bound (T := h) hlam hr hK hτ hρmin i (fun s hs => (hx s (hpos s hs)).mono hsub)
      (fun s hs => (hg s (hpos s hs)).mono hsub) (by rw [h0]) (by rw [h0])
      (fun s hs => hρ s (hpos s hs)) (fun s hs => hρg s (hpos s hs)) (fun s hs => hxg s (hpos s hs))
      (fun s hs => hsmall s (hpos s hs)) (fun s hs => hsep s (hpos s hs)) (fun s hs => hY s (hpos s hs))
      (fun s hs => hMt s (hpos s hs)) t ⟨ht0, ht.2⟩).1
  · have hs : -t ∈ Icc 0 h := ⟨by linarith, by linarith [ht.1]⟩
    have hxr := hasDerivWithinAt_rev (odeField_revC 0 lam) hh hx
    have hgr := hasDerivWithinAt_rev (intField_revC 0 lam) hh hg
    rw [neg_neg] at hxr hgr
    have hB := (pair_rel_bound (T := h) (x := fun s => revC (x (-s))) (g := fun s => revC (g (-s)))
      (ρ := fun s => ρ (-s)) hlam hr hK hτ hρmin i hxr hgr (by simp only [neg_zero, h0])
      (by simp only [neg_zero, h0])
      (fun s hs => hρ (-s) (hneg s hs)) (fun s hs => hρg (-s) (hneg s hs))
      (fun s hs j => by simpa only [neg_sq, revC] using hxg (-s) (hneg s hs) j)
      (fun s hs => by simpa only [neg_sq] using hsmall (-s) (hneg s hs))
      (fun s hs => hsep (-s) (hneg s hs)) (fun s hs => hY (-s) (hneg s hs))
      (fun s hs => by simpa only [neg_sq] using hMt (-s) (hneg s hs)) (-t) hs).1
    simpa only [neg_neg, revC, neg_sq] using hB

end KineticRiesz.Impl.LaneU.RelVar
