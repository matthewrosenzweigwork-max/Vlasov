module

public import KineticRiesz.Impl.LaneC.ShiftsGoodMajLip
public import KineticRiesz.Impl.LaneC.ShiftsAdd

/-!
# S2 (eq:good): the smooth majorants and `J^H`, `J_far` are Lipschitz in the target with a
polynomial constant (l.1947-1948: "The smooth majorants have Lipschitz constants bounded by a fixed
power of `N`").

`Q = N^{K₀⁺+1}` bounds `1/M`, `N/H`; per scale the constant is `≤ 5(1+6c₀) Q^{α+2}`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set KineticRiesz KineticRiesz.LaneC.Sec2
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Product rule for the one-sided Lipschitz bound of a scale term. -/
theorem term_lip_le {P P' F F' G G' a b ℓp ℓf ℓg x : ℝ} (hP' : P' ≤ 1) (hP'0 : 0 ≤ P')
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hG0 : 0 ≤ G) (hG1 : G ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : |P - P'| ≤ ℓp * x) (hF : |F - F'| ≤ ℓf * x) (hG : |G - G'| ≤ ℓg * x) :
    P * (a * F + b * G) ≤ P' * (a * F' + b * G') + (ℓp * (a + b) + a * ℓf + b * ℓg) * x := by
  have e : P * (a * F + b * G) - P' * (a * F' + b * G') =
      (P - P') * (a * F + b * G) + P' * (a * (F - F') + b * (G - G')) := by ring
  have h1 : (P - P') * (a * F + b * G) ≤ ℓp * x * (a + b) := by
    have hX : 0 ≤ a * F + b * G := by positivity
    have hX1 : a * F + b * G ≤ a + b := by nlinarith
    calc (P - P') * (a * F + b * G) ≤ |P - P'| * (a * F + b * G) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hX
      _ ≤ ℓp * x * (a + b) := mul_le_mul hP hX1 hX ((abs_nonneg _).trans hP)
  have hY : a * (F - F') + b * (G - G') ≤ a * (ℓf * x) + b * (ℓg * x) := by
    have := (le_abs_self (F - F')).trans hF; have := (le_abs_self (G - G')).trans hG
    nlinarith
  have hY0 : 0 ≤ a * (ℓf * x) + b * (ℓg * x) := by
    have := (abs_nonneg (F - F')).trans hF; have := (abs_nonneg (G - G')).trans hG
    positivity
  have h2 : P' * (a * (F - F') + b * (G - G')) ≤ a * (ℓf * x) + b * (ℓg * x) := by
    by_cases hs : 0 ≤ a * (F - F') + b * (G - G')
    · calc P' * (a * (F - F') + b * (G - G')) ≤ 1 * (a * (F - F') + b * (G - G')) :=
            mul_le_mul_of_nonneg_right hP' hs
        _ ≤ _ := by rw [one_mul]; exact hY
    · push Not at hs
      nlinarith
  nlinarith

/-- Scale bounds behind the polynomial Lipschitz constant. -/
theorem scale_poly_bounds {N δ H α M K₀ L : ℝ} (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hM : 0 < M)
    (hMK : N ^ (-K₀) ≤ M) (hMH : M ≤ H) (hH1 : H ≤ 1) (hα : 0 ≤ α) (hML : M ≤ L) (hL1 : L ≤ 1) :
    (1 ≤ N ^ (max K₀ 0 + 1)) ∧ (3 * L)⁻¹ ≤ N ^ (max K₀ 0 + 1) ∧
      H * L ^ (-α - 1) ≤ (N ^ (max K₀ 0 + 1)) ^ (α + 1) ∧
      (deltaL N δ H α L)⁻¹ ≤ N ^ (max K₀ 0 + 1) ∧
      L ^ (-α) * (deltaL N δ H α L)⁻¹ ≤ N ^ (max K₀ 0 + 1) ∧ L ^ (-α) ≤ (N ^ (max K₀ 0 + 1)) ^ α ∧
      0 < deltaL N δ H α L := by
  set Q := N ^ (max K₀ 0 + 1) with hQ
  have hN0 : 0 < N := by linarith
  have hL : 0 < L := hM.trans_le hML
  have hH : 0 < H := hM.trans_le hMH
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hN (by positivity)
  have hNK : N ^ (max K₀ 0) ≤ Q := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hMinv : M⁻¹ ≤ N ^ (max K₀ 0) := by
    have h1 : N ^ (-max K₀ 0) ≤ M :=
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith [le_max_left K₀ 0])).trans hMK
    rw [Real.rpow_neg hN0.le] at h1
    exact (inv_le_comm₀ hM (by positivity : (0 : ℝ) < N ^ max K₀ 0)).2 h1
  have hLinv : L⁻¹ ≤ Q := ((inv_anti₀ hM hML).trans hMinv).trans hNK
  have hNH : N * H⁻¹ ≤ Q := by
    rw [hQ, Real.rpow_add hN0, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ hM hMH).trans hMinv) hN0.le
  have hLa : 1 ≤ L ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hL hL1 (by linarith)
  have hNd : N⁻¹ ≤ N ^ (-1 + δ) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hδL : 0 < deltaL N δ H α L := by unfold deltaL; positivity
  have hδinv : (deltaL N δ H α L)⁻¹ ≤ N * H⁻¹ := by
    have h1 : N⁻¹ * H ≤ deltaL N δ H α L := by
      unfold deltaL
      calc N⁻¹ * H ≤ N ^ (-1 + δ) * H * 1 := by rw [mul_one]; gcongr
        _ ≤ _ := by gcongr
    calc (deltaL N δ H α L)⁻¹ ≤ (N⁻¹ * H)⁻¹ := inv_anti₀ (by positivity) h1
      _ = N * H⁻¹ := by rw [mul_inv, inv_inv]
  have hLα : L ^ (-α) = L⁻¹ ^ α := by rw [Real.rpow_neg hL.le, Real.inv_rpow hL.le]
  refine ⟨hQ1, ?_, ?_, hδinv.trans hNH, ?_, ?_, hδL⟩
  · refine le_trans ?_ hLinv
    exact inv_anti₀ hL (by linarith)
  · have e : L ^ (-α - 1) = L⁻¹ ^ (α + 1) := by
      rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg hL.le, Real.inv_rpow hL.le]
    rw [e]
    calc H * L⁻¹ ^ (α + 1) ≤ 1 * L⁻¹ ^ (α + 1) := by gcongr
      _ = L⁻¹ ^ (α + 1) := one_mul _
      _ ≤ Q ^ (α + 1) := Real.rpow_le_rpow (by positivity) hLinv (by linarith)
  · have e : L ^ (-α) * (deltaL N δ H α L)⁻¹ = (N ^ (-1 + δ) * H)⁻¹ := by
      unfold deltaL
      have : 0 < L ^ (-α) := by positivity
      field_simp
    rw [e]
    refine le_trans ?_ hNH
    calc (N ^ (-1 + δ) * H)⁻¹ ≤ (N⁻¹ * H)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
      _ = N * H⁻¹ := by rw [mul_inv, inv_inv]
  · rw [hLα]; exact Real.rpow_le_rpow (by positivity) hLinv hα

/-- Per-scale Lipschitz constant of the `g` summand, `≤ 5(1+6c₀) Q^{α+2}`. -/
theorem gterm_lip {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hst : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ c₀ * |a - b|)
    {N δ H α M K₀ L : ℝ} (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hM : 0 < M)
    (hMK : N ^ (-K₀) ≤ M) (hMH : M ≤ H) (hH1 : H ≤ 1) (hα : 0 ≤ α) (hML : M ≤ L) (hL1 : L ≤ 1)
    (z₁ z₂ z' : Phase d) :
    posMaj L (z₁.1 - z'.1) * (H * L ^ (-α - 1) * fastMaj (deltaL N δ H α L) (z₁.2 - z'.2) +
        L ^ (-α) * (deltaL N δ H α L)⁻¹ * bandMaj (deltaL N δ H α L) (z₁.2 - z'.2)) ≤
      posMaj L (z₂.1 - z'.1) * (H * L ^ (-α - 1) * fastMaj (deltaL N δ H α L) (z₂.2 - z'.2) +
        L ^ (-α) * (deltaL N δ H α L)⁻¹ * bandMaj (deltaL N δ H α L) (z₂.2 - z'.2)) +
      5 * (1 + 6 * c₀) * (N ^ (max K₀ 0 + 1)) ^ (α + 2) * ‖z₁ - z₂‖ := by
  obtain ⟨hQ1, hP, ha, hδi, hb, -, hδL⟩ := scale_poly_bounds hN hδ hM hMK hMH hH1 hα hML hL1
  set Q := N ^ (max K₀ 0 + 1)
  have hL : 0 < L := hM.trans_le hML
  have hH : 0 < H := hM.trans_le hMH
  set c := 1 + 6 * c₀ with hc
  have hc0 : 0 < c := by positivity
  set δL := deltaL N δ H α L
  have hx1 : ‖(z₁.1 - z'.1) - (z₂.1 - z'.1)‖ ≤ ‖z₁ - z₂‖ := by
    rw [sub_sub_sub_cancel_right]; exact norm_fst_le (z₁ - z₂)
  have hx2 : ‖(z₁.2 - z'.2) - (z₂.2 - z'.2)‖ ≤ ‖z₁ - z₂‖ := by
    rw [sub_sub_sub_cancel_right]; exact norm_snd_le (z₁ - z₂)
  have hPl := (posMaj_lip hc₀ hst hL (z₁.1 - z'.1) (z₂.1 - z'.1)).trans
    (mul_le_mul_of_nonneg_left hx1 (by positivity))
  have hFl := (fastMaj_lip hc₀ hst hδL (z₁.2 - z'.2) (z₂.2 - z'.2)).trans
    (mul_le_mul_of_nonneg_left hx2 (by positivity))
  have hBl := (bandMaj_lip hc₀ hst hδL (z₁.2 - z'.2) (z₂.2 - z'.2)).trans
    (mul_le_mul_of_nonneg_left hx2 (by positivity))
  have hmain := term_lip_le (posMaj_le_one L (z₂.1 - z'.1)) (posMaj_nonneg L _)
    (fastMaj_nonneg δL (z₁.2 - z'.2)) (fastMaj_le_one δL _) (bandMaj_nonneg δL (z₁.2 - z'.2))
    (bandMaj_le_one δL _) (by positivity : 0 ≤ H * L ^ (-α - 1))
    (by positivity : 0 ≤ L ^ (-α) * δL⁻¹) hPl hFl hBl
  refine hmain.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  -- arithmetic on the constant
  set a := H * L ^ (-α - 1)
  set b := L ^ (-α) * δL⁻¹
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hQ0 : 0 ≤ Q := by linarith
  have hQa : Q ^ (α + 1) * Q = Q ^ (α + 2) := by
    rw [← Real.rpow_add_one (by linarith : Q ≠ 0)]; ring_nf
  have hQ2 : Q * Q ≤ Q ^ (α + 2) := by
    rw [← hQa]
    exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hQ1 (by linarith)) hQ0
  have hQ1a : Q ≤ Q ^ (α + 1) := Real.self_le_rpow_of_one_le hQ1 (by linarith)
  have e1 : c / (3 * L) = c * (3 * L)⁻¹ := div_eq_mul_inv _ _
  have e2 : c / δL = c * δL⁻¹ := div_eq_mul_inv _ _
  have e3 : 2 * c / δL = 2 * c * δL⁻¹ := div_eq_mul_inv _ _
  rw [e1, e2, e3]
  have t1 : c * (3 * L)⁻¹ * (a + b) ≤ c * (Q * (Q ^ (α + 1) + Q)) := by
    rw [mul_assoc]; gcongr
  have t2 : a * (c * δL⁻¹) ≤ c * (Q ^ (α + 1) * Q) := by
    rw [mul_left_comm]; gcongr
  have t3 : b * (2 * c * δL⁻¹) ≤ 2 * c * (Q * Q) := by
    rw [mul_left_comm]; gcongr
  have : c * (Q * (Q ^ (α + 1) + Q)) + c * (Q ^ (α + 1) * Q) + 2 * c * (Q * Q) ≤
      5 * c * Q ^ (α + 2) := by
    have h4 : Q * Q ^ (α + 1) = Q ^ (α + 2) := by rw [mul_comm]; exact hQa
    nlinarith
  linarith

/-- **Lipschitz bound for `g` in the first point** with the polynomial constant. -/
theorem gMaj_lip_fst {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hst : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ c₀ * |a - b|)
    {N δ H α M r₀ K₀ : ℝ} (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hM : 0 < M)
    (hMK : N ^ (-K₀) ≤ M) (hMH : M ≤ H) (hH1 : H ≤ 1) (hα : 0 ≤ α) (hr₀ : r₀ ≤ 1)
    (z₁ z₂ z' : Phase d) :
    gMaj N δ H α M r₀ z₁ z' ≤ gMaj N δ H α M r₀ z₂ z' +
      (max K₀ 0 / Real.log 2 * Real.log N + 1) *
        (5 * (1 + 6 * c₀) * (N ^ (max K₀ 0 + 1)) ^ (α + 2)) * ‖z₁ - z₂‖ := by
  obtain ⟨n, hn⟩ := exists_dyadic_lt hM
  rw [gMaj_eq_sum N δ H α r₀ hn, gMaj_eq_sum N δ H α r₀ hn]
  set F := (Finset.range n).filter
    (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀)
  set ℓ := 5 * (1 + 6 * c₀) * (N ^ (max K₀ 0 + 1)) ^ (α + 2)
  have hℓ : 0 ≤ ℓ := by
    have : 0 < N := by linarith
    positivity
  have hsum := Finset.sum_le_sum fun m (hm : m ∈ F) =>
    gterm_lip (d := d) hc₀ hst hN hδ hM hMK hMH hH1 hα (Finset.mem_filter.1 hm).2.1
      ((Finset.mem_filter.1 hm).2.2.trans hr₀) z₁ z₂ z'
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard := card_scales_le (r₀ := r₀) hN hMK n
  have : (F.card : ℝ) * (ℓ * ‖z₁ - z₂‖) ≤
      (max K₀ 0 / Real.log 2 * Real.log N + 1) * ℓ * ‖z₁ - z₂‖ := by
    have h' := mul_le_mul_of_nonneg_right hcard (mul_nonneg hℓ (norm_nonneg (z₁ - z₂)))
    calc (F.card : ℝ) * (ℓ * ‖z₁ - z₂‖) ≤ _ := h'
      _ = _ := by ring
  linarith

/-- **Lipschitz bound for `g_far` in the first point.** -/
theorem gFar_lip_fst {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hst : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ c₀ * |a - b|)
    {N δ H α M r₀ K₀ : ℝ} (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hM : 0 < M)
    (hMK : N ^ (-K₀) ≤ M) (hMH : M ≤ H) (hH1 : H ≤ 1) (hα : 0 ≤ α) (hr₀ : r₀ ≤ 1)
    (z₁ z₂ z' : Phase d) :
    gFar H α r₀ z₁ z' ≤ gFar H α r₀ z₂ z' +
      (max K₀ 0 / Real.log 2 * Real.log N + 1) *
        (5 * (1 + 6 * c₀) * (N ^ (max K₀ 0 + 1)) ^ (α + 2)) * ‖z₁ - z₂‖ := by
  obtain ⟨n, hn⟩ := exists_dyadic_lt hM
  have hH : 0 < H := hM.trans_le hMH
  have e : ∀ z : Phase d, gFar H α r₀ z z' = ∑ m ∈ (Finset.range n).filter
      (fun m : ℕ => H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) := fun z => by
    unfold gFar
    rw [Finset.sum_filter]
    refine tsum_eq_sum fun m hm => ?_
    have hmn : n ≤ m := by simpa using hm
    rw [ite_eq_right_iff.2]
    exact fun h => absurd (hn m hmn) (not_lt.2 (hMH.trans h.1.le))
  rw [e, e]
  set F := (Finset.range n).filter
    (fun m : ℕ => H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀)
  set ℓ := 5 * (1 + 6 * c₀) * (N ^ (max K₀ 0 + 1)) ^ (α + 2)
  have hN0 : 0 < N := by linarith
  have hx1 : ‖(z₁.1 - z'.1) - (z₂.1 - z'.1)‖ ≤ ‖z₁ - z₂‖ := by
    rw [sub_sub_sub_cancel_right]; exact norm_fst_le (z₁ - z₂)
  have hterm : ∀ m ∈ F, ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z₁.1 - z'.1) ≤
      ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z₂.1 - z'.1) +
        ℓ * ‖z₁ - z₂‖ := by
    intro m hm
    have hm' := (Finset.mem_filter.1 hm).2
    set L := (2 : ℝ) ^ (-(m : ℝ))
    have hL : 0 < L := by positivity
    obtain ⟨hQ1, hP, -, -, -, hLa, -⟩ := scale_poly_bounds (δ := δ) hN hδ hM hMK hMH hH1 hα
      (hMH.trans hm'.1.le) (hm'.2.trans hr₀)
    set Q := N ^ (max K₀ 0 + 1)
    have hpl := (posMaj_lip hc₀ hst hL (z₁.1 - z'.1) (z₂.1 - z'.1)).trans
      (mul_le_mul_of_nonneg_left hx1 (by positivity))
    have hLa0 : 0 ≤ L ^ (-α) := by positivity
    have h1 : L ^ (-α) * posMaj L (z₁.1 - z'.1) - L ^ (-α) * posMaj L (z₂.1 - z'.1) ≤
        L ^ (-α) * ((1 + 6 * c₀) / (3 * L) * ‖z₁ - z₂‖) := by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hpl) hLa0
    have h2 : L ^ (-α) * ((1 + 6 * c₀) / (3 * L)) ≤ ℓ := by
      have hQa : Q ^ α * Q ≤ Q ^ (α + 2) := by
        rw [← Real.rpow_add_one (by linarith : Q ≠ 0)]
        exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      rw [div_eq_mul_inv]
      calc L ^ (-α) * ((1 + 6 * c₀) * (3 * L)⁻¹) = (1 + 6 * c₀) * (L ^ (-α) * (3 * L)⁻¹) := by ring
        _ ≤ (1 + 6 * c₀) * (Q ^ α * Q) := by gcongr
        _ ≤ (1 + 6 * c₀) * Q ^ (α + 2) := by gcongr
        _ ≤ ℓ := by
            have : 0 ≤ (1 + 6 * c₀) * Q ^ (α + 2) := by positivity
            simp only [ℓ]; nlinarith
    have h3 : L ^ (-α) * ((1 + 6 * c₀) / (3 * L) * ‖z₁ - z₂‖) ≤ ℓ * ‖z₁ - z₂‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hsubF : F ⊆ (Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hMH.trans hm.2.1.le, hm.2.2⟩
  have hcard := (Nat.cast_le.2 (Finset.card_le_card hsubF)).trans
    (card_scales_le (r₀ := r₀) hN hMK n)
  have hℓ : 0 ≤ ℓ := by positivity
  have : (F.card : ℝ) * (ℓ * ‖z₁ - z₂‖) ≤
      (max K₀ 0 / Real.log 2 * Real.log N + 1) * ℓ * ‖z₁ - z₂‖ := by
    have h' := mul_le_mul_of_nonneg_right hcard (mul_nonneg hℓ (norm_nonneg (z₁ - z₂)))
    calc (F.card : ℝ) * (ℓ * ‖z₁ - z₂‖) ≤ _ := h'
      _ = _ := by ring
  linarith

/-- Generic: a time integral of a kernel one-sided Lipschitz in the first point, along a
Lipschitz flow, is one-sided Lipschitz with constant `H·Λ·Lf`. -/
theorem timeInt_lip {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    {Lf : ℝ≥0} (hLf : ∀ a b, LipschitzWith Lf (flowAt Zf a b))
    (g : Phase d → Phase d → ℝ) (hgc : Continuous fun p : Phase d × Phase d => g p.1 p.2)
    {Λ H t : ℝ} (hΛ0 : 0 ≤ Λ) (hg : ∀ y₁ y₂ y', g y₁ y' ≤ g y₂ y' + Λ * ‖y₁ - y₂‖)
    (hH : 0 ≤ H) (ht : 0 ≤ t) (z₁ z₂ z' : Phase d) :
    (∫ w in (max (t - H) 0)..t, g (flowAt Zf w t z₁) (flowAt Zf w t z')) ≤
      (∫ w in (max (t - H) 0)..t, g (flowAt Zf w t z₂) (flowAt Zf w t z')) +
        H * (Λ * Lf) * ‖z₁ - z₂‖ := by
  have hat : max (t - H) 0 ≤ t := max_le (by linarith) ht
  have hta : t - max (t - H) 0 ≤ H := by have := le_max_left (t - H) 0; linarith
  have hXc : ∀ y : Phase d, Continuous fun s : ℝ => flowAt Zf s t y := fun y =>
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hG : ∀ y : Phase d, Continuous fun s => g (flowAt Zf s t y) (flowAt Zf s t z') := fun y =>
    (hgc.comp ((hXc y).prodMk (hXc z'))).congr fun s => rfl
  set c : ℝ := Λ * Lf * ‖z₁ - z₂‖ with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ s, g (flowAt Zf s t z₁) (flowAt Zf s t z') ≤
      g (flowAt Zf s t z₂) (flowAt Zf s t z') + c := fun s => by
    refine (hg _ _ _).trans (add_le_add le_rfl ?_)
    rw [hc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hΛ0
    have := (hLf s t).dist_le_mul z₁ z₂
    rwa [dist_eq_norm, dist_eq_norm] at this
  have h1 : (∫ w in (max (t - H) 0)..t, g (flowAt Zf w t z₁) (flowAt Zf w t z')) ≤
      ∫ w in (max (t - H) 0)..t, (g (flowAt Zf w t z₂) (flowAt Zf w t z') + c) :=
    intervalIntegral.integral_mono_on hat ((hG z₁).intervalIntegrable _ _)
      (((hG z₂).add continuous_const).intervalIntegrable _ _) fun s _ => hpt s
  have h2 : (∫ w in (max (t - H) 0)..t, (g (flowAt Zf w t z₂) (flowAt Zf w t z') + c)) =
      (∫ w in (max (t - H) 0)..t, g (flowAt Zf w t z₂) (flowAt Zf w t z')) +
        (t - max (t - H) 0) * c := by
    rw [intervalIntegral.integral_add ((hG z₂).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  have h3 : (t - max (t - H) 0) * c ≤ H * c := mul_le_mul_of_nonneg_right hta hc0
  have h4 : H * (Λ * Lf) * ‖z₁ - z₂‖ = H * c := by rw [hc]; ring
  rw [h4]
  linarith

end KineticRiesz.Impl.LaneC.ShiftsAux
