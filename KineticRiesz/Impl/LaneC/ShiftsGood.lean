module

public import KineticRiesz.Impl.LaneC.ShiftsGoodUnif
public import KineticRiesz.Impl.LaneC.ShiftsGoodLip
public import KineticRiesz.Impl.LaneC.ShiftsGoodFar
public import KineticRiesz.Impl.LaneC.ShiftsGoodMean
public import KineticRiesz.Impl.LaneC.ShiftsGoodAsym

/-!
# S2 (eq:good, l.1925-1958): `shift_good`

Route = source: for each of the two clauses of the good event (threshold `N^{-δ/4}` for `J^H`,
threshold `1` for `J_far`) apply the uniform Chernoff bound `pi_exists_sum_gt_le` with
`φ = J/(N-1)`: values in `[0, B]` (eq:J / `Jfar_le`), conditional mean from eq:J and `f_t ≤ Cω_t`,
Lipschitz constant a fixed power of `N`, far bound (`‖z - z_k‖ ≥ R = N^{a₁}`), grid step `N^{-a₂}`.
The large-`N` inequalities are `good_asym`; the constant is `C = 1`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Joint continuity of a time integral along the flow. -/
theorem continuous_timeInt₂ {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    (g : Phase d → Phase d → ℝ) (hgc : Continuous fun p : Phase d × Phase d => g p.1 p.2)
    (a t : ℝ) :
    Continuous fun p : Phase d × Phase d =>
      ∫ w in a..t, g (flowAt Zf w t p.1) (flowAt Zf w t p.2) := by
  have hF : Continuous fun q : (Phase d × Phase d) × ℝ =>
      g (flowAt Zf q.2 t q.1.1) (flowAt Zf q.2 t q.1.2) :=
    hgc.comp ((hfc.comp (continuous_snd.prodMk (continuous_const.prodMk
      (continuous_fst.comp continuous_fst)))).prodMk
      (hfc.comp (continuous_snd.prodMk (continuous_const.prodMk
        (continuous_snd.comp continuous_fst)))))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : Phase d × Phase d) (w : ℝ) => g (flowAt Zf w t p.1) (flowAt Zf w t p.2)) hF a t

/-- Generic clause: `φ = J/(n-1)` in `pi_exists_sum_gt_le`. -/
theorem clause_div (μ : Measure (Phase d)) [IsProbabilityMeasure μ] {N : ℕ}
    (S : Finset (Fin N)) (J : Phase d → Phase d → ℝ)
    (hJc : Continuous fun p : Phase d × Phase d => J p.1 p.2) (hJ0 : ∀ y x, 0 ≤ J y x)
    {n B mJ Lj εJ R η a b : ℝ} (hn : 1 < n) (hB : 0 < B) (hJB : ∀ y x, J y x / (n - 1) ≤ B)
    (hm : ∀ y, ∫ x, J y x ∂μ ≤ mJ) (hLj : 0 ≤ Lj)
    (hlip : ∀ y y' x, J y x ≤ J y' x + Lj * ‖y - y'‖) (hR : 0 ≤ R) (hη : 0 < η)
    (hfar : ∀ y x, R ≤ ‖y - x‖ → J y x ≤ εJ) (hb1 : S.card * (εJ / (n - 1)) ≤ b)
    (hb2 : a + B + S.card * (Lj / (n - 1) * (d * η)) ≤ b) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∃ y, b < ∑ k ∈ S, J y (Z k) / (n - 1)} ≤
      ENNReal.ofReal (S.card * (2 * R / η + 3) ^ (2 * d) *
        Real.exp ((-a + 2 * S.card * (mJ / (n - 1))) / B)) := by
  have hn1 : 0 < n - 1 := by linarith
  refine pi_exists_sum_gt_le μ S (fun y x => J y x / (n - 1)) (hJc.div_const _) hB
    (fun y x => div_nonneg (hJ0 y x) hn1.le) hJB (fun y => ?_) (div_nonneg hLj hn1.le)
    (fun y y' x => ?_) hR hη (fun y x h => div_le_div_of_nonneg_right (hfar y x h) hn1.le) hb1 hb2
  · rw [integral_div]; exact div_le_div_of_nonneg_right (hm y) hn1.le
  · have := div_le_div_of_nonneg_right (hlip y y' x) hn1.le
    rw [add_div] at this
    calc J y x / (n - 1) ≤ J y' x / (n - 1) + Lj * ‖y - y'‖ / (n - 1) := this
      _ = J y' x / (n - 1) + Lj / (n - 1) * ‖y - y'‖ := by ring

/-- Generic clause finisher with the threshold split `a = b/2`. -/
theorem clause_final (μ : Measure (Phase d)) [IsProbabilityMeasure μ] {N : ℕ}
    (S : Finset (Fin N)) (J : Phase d → Phase d → ℝ)
    (hJc : Continuous fun p : Phase d × Phase d => J p.1 p.2) (hJ0 : ∀ y x, 0 ≤ J y x)
    {B mJ Lj εJ R η b E : ℝ} (hN2 : (2 : ℝ) ≤ N) (hB : 0 < B)
    (hJB : ∀ y x, J y x / ((N : ℝ) - 1) ≤ B) (hm : ∀ y, ∫ x, J y x ∂μ ≤ mJ) (hLj : 0 ≤ Lj)
    (hlip : ∀ y y' x, J y x ≤ J y' x + Lj * ‖y - y'‖) (hR : 0 ≤ R) (hη : 0 < η)
    (hfar : ∀ y x, R ≤ ‖y - x‖ → J y x ≤ εJ) (hε0 : 0 ≤ εJ) (hm0 : 0 ≤ mJ)
    (hb1 : 2 * εJ ≤ b) (hb2 : b / 2 + B + N * (Lj * (d * η)) ≤ b) (hm' : 4 * mJ ≤ b / 4)
    (hexp : (N : ℝ) * (2 * R / η + 3) ^ (2 * d) * Real.exp (-(b / 4) / B) ≤ E) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∃ y, b < ∑ k ∈ S, J y (Z k) / ((N : ℝ) - 1)} ≤
      ENNReal.ofReal E := by
  have hn1 : (0 : ℝ) < N - 1 := by linarith
  have hcard : (S.card : ℝ) ≤ N := by
    have := S.card_le_univ; rw [Fintype.card_fin] at this; exact_mod_cast this
  have hc2 : ∀ x : ℝ, 0 ≤ x → S.card * (x / ((N : ℝ) - 1)) ≤ 2 * x := fun x hx => by
    rw [mul_div_assoc', div_le_iff₀ hn1]
    nlinarith
  have hdη : 0 ≤ (d : ℝ) * η := by positivity
  refine (clause_div μ S J hJc hJ0 (n := N) (a := b / 2) (b := b) (by linarith) hB hJB hm hLj hlip
    hR hη hfar ((hc2 εJ hε0).trans hb1) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have h1 : Lj / ((N : ℝ) - 1) ≤ Lj := div_le_self hLj (by linarith)
    have h2 : (S.card : ℝ) * (Lj / ((N : ℝ) - 1) * (d * η)) ≤ N * (Lj * (d * η)) :=
      mul_le_mul hcard (mul_le_mul_of_nonneg_right h1 hdη) (by positivity) (by linarith)
    linarith
  · have hX : (-(b / 2) + 2 * S.card * (mJ / ((N : ℝ) - 1))) / B ≤ -(b / 4) / B := by
      refine div_le_div_of_nonneg_right ?_ hB.le
      have := hc2 mJ hm0
      nlinarith
    calc (S.card : ℝ) * (2 * R / η + 3) ^ (2 * d) *
          Real.exp ((-(b / 2) + 2 * S.card * (mJ / ((N : ℝ) - 1))) / B)
        ≤ N * (2 * R / η + 3) ^ (2 * d) * Real.exp (-(b / 4) / B) := by
          gcongr
      _ ≤ E := hexp

section Flow

variable {K : Pos d → Pos d} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- Far bound for `J^H`: `‖y - x‖ ≥ R ⇒ J^H(y,x) ≤ H² + S · 72k Q^α / R`. -/
theorem Jmaj_far_le (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    {Λ : ℝ≥0} (hΛ : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith Λ (vlasovForce K (f u))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) {k : ℕ} (hk : 0 < k) {P Cr : ℝ}
    (hdrift : ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(flowAt Zf u t z).2 - z.2‖ ≤ P)
    (hrow : ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖(flowAt Zf u t z).1 - z.1 - (u - t) • z.2‖ ≤ Cr * (u - t) ^ 2) (hCr : 0 ≤ Cr)
    {N δ H α M r₀ K₀ R : ℝ} (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hM : 0 < M) (hMK : N ^ (-K₀) ≤ M)
    (hMH : M ≤ H) (hH1 : H ≤ 1) (hα : 0 ≤ α) (hr₀ : r₀ ≤ 1)
    (hsmall : (Λ : ℝ) * ((t - max (t - H) 0) / k) ^ 2 ≤ 1 / 8)
    (hδL : ∀ L : ℝ, M ≤ L → deltaL N δ H α L ≤ R / 12) (hR : 8 * P + 4 * Cr + 13 ≤ R)
    (y x : Phase d) (hyx : R ≤ ‖y - x‖) :
    Jmaj N δ H α M r₀ Zf t y x ≤ H ^ 2 + (max K₀ 0 / Real.log 2 * Real.log N + 1) *
      (72 * k * (N ^ (max K₀ 0 + 1)) ^ α / R) := by
  obtain ⟨n, hn⟩ := exists_dyadic_lt hM
  have hH : 0 < H := hM.trans_le hMH
  have hN0 : 0 < N := by linarith
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hdrift 0 ⟨le_rfl, T.2⟩ 0 ⟨le_rfl, T.2⟩ y)
  have hR0 : 0 < R := by linarith
  have hwin := window_far hdrift hrow hCr ht hH1 hR y x hyx
  set F := (Finset.range n).filter
    (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hF
  have h := timeInt_far_le hZ hfc hΛ ht hH hR0 hk hsmall (gMaj N δ H α M r₀) (continuous_gMaj₂ hM)
    (fun y y' => gMaj_nonneg hN0 hH.le hM y y') F
    (fun m => H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1)) (fun m => (2 : ℝ) ^ (-(m : ℝ)))
    (fun m => by positivity)
    (fun m hm => ⟨by positivity, ((Finset.mem_filter.1 hm).2.2).trans hr₀⟩)
    (fun y y' hyy => gMaj_far_pt hr₀ hδL hH hN0 hn y y' hyy) y x hwin
  refine (le_of_eq_of_le rfl h).trans (add_le_add le_rfl ?_)
  set c := 72 * (k : ℝ) * (N ^ (max K₀ 0 + 1)) ^ α / R
  have hterm : ∀ m ∈ F, H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) *
      (k * (72 * (2 : ℝ) ^ (-(m : ℝ)) / R)) ≤ c := by
    intro m hm
    have hm' := (Finset.mem_filter.1 hm).2
    set L := (2 : ℝ) ^ (-(m : ℝ))
    have hL : 0 < L := by positivity
    obtain ⟨-, -, -, -, -, hLa, -⟩ := scale_poly_bounds (δ := δ) hN hδ hM hMK hMH hH1 hα hm'.1
      (hm'.2.trans hr₀)
    have e : H * L ^ (-α - 1) * (k * (72 * L / R)) = H * L ^ (-α) * (72 * k / R) := by
      rw [Real.rpow_sub_one hL.ne']; field_simp
    rw [e]
    have : H * L ^ (-α) ≤ (N ^ (max K₀ 0 + 1)) ^ α := by
      calc H * L ^ (-α) ≤ 1 * L ^ (-α) := by gcongr
        _ ≤ _ := by rw [one_mul]; exact hLa
    have h72 : 0 ≤ 72 * (k : ℝ) / R := by positivity
    calc H * L ^ (-α) * (72 * k / R) ≤ (N ^ (max K₀ 0 + 1)) ^ α * (72 * k / R) :=
          mul_le_mul_of_nonneg_right this h72
      _ = c := by simp only [c]; ring
  have hc0 : 0 ≤ c := by positivity
  calc ∑ m ∈ F, H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) * (k * (72 * (2 : ℝ) ^ (-(m : ℝ)) / R))
      ≤ ∑ _m ∈ F, c := Finset.sum_le_sum hterm
    _ = F.card * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_scales_le hN hMK n) hc0

/-- Far bound for `J_far`: `‖y - x‖ ≥ R ⇒ J_far(y,x) ≤ H² + S · 72k Q^α / R`. -/
theorem Jfar_far_le (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    {Λ : ℝ≥0} (hΛ : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith Λ (vlasovForce K (f u))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) {k : ℕ} (hk : 0 < k) {P Cr : ℝ}
    (hdrift : ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(flowAt Zf u t z).2 - z.2‖ ≤ P)
    (hrow : ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖(flowAt Zf u t z).1 - z.1 - (u - t) • z.2‖ ≤ Cr * (u - t) ^ 2) (hCr : 0 ≤ Cr)
    {N H α M r₀ K₀ R : ℝ} (hN : 1 ≤ N) (hM : 0 < M) (hMK : N ^ (-K₀) ≤ M)
    (hMH : M ≤ H) (hH1 : H ≤ 1) (hα : 0 ≤ α) (hr₀ : r₀ ≤ 1)
    (hsmall : (Λ : ℝ) * ((t - max (t - H) 0) / k) ^ 2 ≤ 1 / 8) (hR : 8 * P + 4 * Cr + 13 ≤ R)
    (y x : Phase d) (hyx : R ≤ ‖y - x‖) :
    Jfar H α r₀ Zf t y x ≤ H ^ 2 + (max K₀ 0 / Real.log 2 * Real.log N + 1) *
      (72 * k * (N ^ (max K₀ 0 + 1)) ^ α / R) := by
  obtain ⟨n, hn⟩ := exists_dyadic_lt hM
  have hH : 0 < H := hM.trans_le hMH
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hdrift 0 ⟨le_rfl, T.2⟩ 0 ⟨le_rfl, T.2⟩ y)
  have hR0 : 0 < R := by linarith
  have hwin := window_far hdrift hrow hCr ht hH1 hR y x hyx
  set F := (Finset.range n).filter
    (fun m : ℕ => H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hF
  have h := timeInt_far_le hZ hfc hΛ ht hH hR0 hk hsmall (gFar H α r₀) (continuous_gFar₂ hH)
    (fun y y' => gFar_nonneg _ _ _ y y') F
    (fun m => ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α)) (fun m => (2 : ℝ) ^ (-(m : ℝ)))
    (fun m => by positivity)
    (fun m hm => ⟨by positivity, ((Finset.mem_filter.1 hm).2.2).trans hr₀⟩)
    (fun y y' _ => gFar_pt hH.le hMH hn y y') y x hwin
  refine (le_of_eq_of_le rfl h).trans (add_le_add le_rfl ?_)
  set c := 72 * (k : ℝ) * (N ^ (max K₀ 0 + 1)) ^ α / R
  have hterm : ∀ m ∈ F, ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) *
      (k * (72 * (2 : ℝ) ^ (-(m : ℝ)) / R)) ≤ c := by
    intro m hm
    have hm' := (Finset.mem_filter.1 hm).2
    set L := (2 : ℝ) ^ (-(m : ℝ))
    have hL : 0 < L := by positivity
    have hL1 : L ≤ 1 := hm'.2.trans hr₀
    obtain ⟨-, -, -, -, -, hLa, -⟩ := scale_poly_bounds (δ := 0) hN le_rfl hM hMK hMH hH1 hα
      (hMH.trans hm'.1.le) hL1
    have e : L ^ (-α) * (k * (72 * L / R)) = L ^ (-α) * L * (72 * k / R) := by
      field_simp
    rw [e]
    have : L ^ (-α) * L ≤ (N ^ (max K₀ 0 + 1)) ^ α := by
      calc L ^ (-α) * L ≤ L ^ (-α) * 1 := by gcongr
        _ ≤ _ := by rw [mul_one]; exact hLa
    have h72 : 0 ≤ 72 * (k : ℝ) / R := by positivity
    calc L ^ (-α) * L * (72 * k / R) ≤ (N ^ (max K₀ 0 + 1)) ^ α * (72 * k / R) :=
          mul_le_mul_of_nonneg_right this h72
      _ = c := by simp only [c]; ring
  have hc0 : 0 ≤ c := by positivity
  have hsubF : F ⊆ (Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hMH.trans hm.2.1.le, hm.2.2⟩
  have hcard := (Nat.cast_le.2 (Finset.card_le_card hsubF)).trans (card_scales_le (r₀ := r₀) hN hMK n)
  calc ∑ m ∈ F, ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (k * (72 * (2 : ℝ) ^ (-(m : ℝ)) / R))
      ≤ ∑ _m ∈ F, c := Finset.sum_le_sum hterm
    _ = F.card * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hc0

theorem num_far {n : ℝ} (hn : 0 < n) (p α : ℝ) : (n ^ p) ^ α / n ^ (p * α + 3) = n ^ (-(3 : ℝ)) := by
  rw [← Real.rpow_mul hn.le, ← Real.rpow_sub hn]; ring_nf

theorem num_lip {n : ℝ} (hn : 0 < n) (p α : ℝ) :
    n * (n ^ p) ^ (α + 2) * n ^ (-(p * (α + 2) + 4)) = n ^ (-(3 : ℝ)) := by
  rw [← Real.rpow_mul hn.le]
  have : n * n ^ (p * (α + 2)) * n ^ (-(p * (α + 2) + 4)) = n ^ (1 + p * (α + 2) + -(p * (α + 2) + 4)) := by
    rw [Real.rpow_add hn, Real.rpow_add hn, Real.rpow_one]
  rw [this]; ring_nf

theorem num_grid {n : ℝ} (hn : 0 < n) (a₁ a₂ : ℝ) : 2 * n ^ a₁ / n ^ (-a₂) = 2 * n ^ (a₁ + a₂) := by
  rw [Real.rpow_neg hn.le, div_inv_eq_mul, Real.rpow_add hn]; ring

/-- `δ_L ≤ δ_M ≤ N^{-κ}` for `L ≥ M`. -/
theorem deltaL_le_of {N δ H α M L κ : ℝ} (hN : 0 < N) (hH : 0 ≤ H) (hM : 0 < M) (hα : 0 ≤ α)
    (hML : M ≤ L) (hδM : deltaL N δ H α M ≤ N ^ (-κ)) : deltaL N δ H α L ≤ N ^ (-κ) := by
  refine le_trans ?_ hδM
  unfold deltaL
  have : L ^ (-α) ≤ M ^ (-α) := Real.rpow_le_rpow_of_nonpos hM hML (by linarith)
  have h0 : 0 ≤ N ^ (-1 + δ) * H := by positivity
  exact mul_le_mul_of_nonneg_left this h0

/-- Clause I of eq:good (threshold `N^{-δ/4}` for `J^H`). -/
theorem clauseI_app (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    {Λ : ℝ≥0} (hΛ : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith Λ (vlasovForce K (f u)))
    {Lf : ℝ≥0} (hLf : ∀ a b, LipschitzWith Lf (flowAt Zf a b)) {P Cr : ℝ}
    (hdrift : ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(flowAt Zf u t z).2 - z.2‖ ≤ P)
    (hrow : ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖(flowAt Zf u t z).1 - z.1 - (u - t) • z.2‖ ≤ Cr * (u - t) ^ 2) (hCr : 0 ≤ Cr)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hst : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ c₀ * |a - b|)
    {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (μ : Measure (Phase d))
    [IsProbabilityMeasure μ] {N : ℕ} {e κ K₀ r₀ δ H M D CJ Cm : ℝ}
    (hR : ShiftRegime d e κ K₀ r₀ δ N H M) (hκ : 0 < κ) (hr₀1 : r₀ ≤ 1) (hα0 : 0 ≤ alpha d e)
    (hsmall : (Λ : ℝ) * ((t - max (t - H) 0) / k) ^ 2 ≤ 1 / 8) (hCJ : 0 < CJ) (hCm : 0 ≤ Cm)
    (hJdiv : ∀ y x, Jmaj N δ H (alpha d e) M r₀ Zf t y x / ((N : ℝ) - 1) ≤
      CJ * (1 + Real.log N) * (N : ℝ) ^ (-δ))
    (hmean : ∀ y, ∫ x, Jmaj N δ H (alpha d e) M r₀ Zf t y x ∂μ ≤ Cm * H ^ 2)
    (F1 : 8 * P + 4 * Cr + 13 ≤ (N : ℝ) ^ ((max K₀ 0 + 1) * alpha d e + 3))
    (F2 : 2 * (N : ℝ) ^ (-(δ / 3) - κ) + 144 * (k : ℝ) * (max K₀ 0 / Real.log 2 * Real.log N + 1) *
      (N : ℝ) ^ (-(3 : ℝ)) ≤ (N : ℝ) ^ (-(δ / 4)))
    (F3 : (N : ℝ) ^ (-(δ / 4)) / 2 + CJ * (1 + Real.log N) * (N : ℝ) ^ (-δ) +
      5 * (1 + 6 * c₀) * Lf * d * (max K₀ 0 / Real.log 2 * Real.log N + 1) *
        (N : ℝ) ^ (-(3 : ℝ)) ≤ (N : ℝ) ^ (-(δ / 4)))
    (F4 : 4 * Cm * (N : ℝ) ^ (-(δ / 3) - κ) ≤ (N : ℝ) ^ (-(δ / 4)) / 4)
    (F7 : (N : ℝ) * (2 * (N : ℝ) ^ ((max K₀ 0 + 1) * alpha d e + 3 +
        ((max K₀ 0 + 1) * (alpha d e + 2) + 4)) + 3) ^ (2 * d) *
      Real.exp (-((N : ℝ) ^ (-(δ / 4)) / 4) / (CJ * (1 + Real.log N) * (N : ℝ) ^ (-δ))) ≤
        (N : ℝ) ^ (-D) / 2)
    (src : Finset (Fin N)) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∃ y, (N : ℝ) ^ (-(δ / 4)) <
      ∑ k ∈ src, Jmaj N δ H (alpha d e) M r₀ Zf t y (Z k) / ((N : ℝ) - 1)} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D) / 2) := by
  obtain ⟨hN2, -, -, hδ0, -, hMK, hMH, hHκ, -, hδM, -, hH2⟩ := hR
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hMK
  have hH : 0 < H := hM.trans_le hMH
  have hH1 : H ≤ 1 := hHκ.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
  have hat : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  set α := alpha d e
  set p := max K₀ 0 + 1 with hp
  set S := max K₀ 0 / Real.log 2 * Real.log N + 1 with hS
  have hS0 : 0 ≤ S := by
    have : 0 ≤ max K₀ 0 / Real.log 2 := div_nonneg (le_max_right _ _) (Real.log_pos
      (by norm_num)).le
    have := Real.log_nonneg hN1
    positivity
  set R := (N : ℝ) ^ (p * α + 3) with hRdef
  set η := (N : ℝ) ^ (-(p * (α + 2) + 4)) with hη
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hdrift 0 ⟨le_rfl, T.2⟩ 0 ⟨le_rfl, T.2⟩ 0)
  have hR13 : 13 ≤ R := by linarith
  have hδL : ∀ L : ℝ, M ≤ L → deltaL N δ H α L ≤ R / 12 := fun L hL =>
    (deltaL_le_of hN0 hH.le hM hα0 hL hδM).trans
      ((Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)).trans (by linarith))
  set Λg := S * (5 * (1 + 6 * c₀) * ((N : ℝ) ^ p) ^ (α + 2)) with hΛg
  have hΛg0 : 0 ≤ Λg := by positivity
  set εJ := H ^ 2 + S * (72 * k * ((N : ℝ) ^ p) ^ α / R) with hεJ
  refine clause_final μ src (Jmaj N δ H α M r₀ Zf t)
    (continuous_timeInt₂ hfc (gMaj N δ H α M r₀) (continuous_gMaj₂ hM) _ t)
    (fun y x => intervalIntegral.integral_nonneg hat fun w _ => gMaj_nonneg hN0 hH.le hM _ _)
    (B := CJ * (1 + Real.log N) * (N : ℝ) ^ (-δ)) (mJ := Cm * H ^ 2) (Lj := H * (Λg * Lf))
    (εJ := εJ) (R := R) (η := η) (b := (N : ℝ) ^ (-(δ / 4)))
    hN2 (by have := Real.log_nonneg hN1; positivity) hJdiv hmean (by positivity)
    (fun y y' x => timeInt_lip hfc hLf (gMaj N δ H α M r₀) (continuous_gMaj₂ hM) hΛg0
      (fun y₁ y₂ y'' => gMaj_lip_fst hc₀ hst hN1 hδ0.le hM hMK hMH hH1 hα0 hr₀1 y₁ y₂ y'')
      hH.le ht.1 y y' x) (by positivity) (by positivity)
    (fun y x hyx => Jmaj_far_le hZ hfc hΛ ht hk hdrift hrow hCr hN1 hδ0.le hM hMK hMH hH1 hα0 hr₀1
      hsmall hδL (by linarith) y x hyx) (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · -- hb1
    have e : 2 * εJ = 2 * H ^ 2 + 144 * (k : ℝ) * S * ((N : ℝ) ^ p) ^ α / R := by
      rw [hεJ]; ring
    rw [e, mul_div_assoc, hRdef, num_far hN0 p α]
    nlinarith
  · -- hb2
    have hLj : (N : ℝ) * (H * (Λg * Lf) * (d * η)) ≤
        5 * (1 + 6 * c₀) * Lf * d * S * (N : ℝ) ^ (-(3 : ℝ)) := by
      have h1 : (N : ℝ) * (H * (Λg * Lf) * (d * η)) ≤ (N : ℝ) * (1 * (Λg * Lf) * (d * η)) := by
        gcongr
      refine h1.trans (le_of_eq ?_)
      rw [hΛg, hη, ← num_lip hN0 p α]; ring
    linarith
  · -- hm'
    nlinarith
  · -- hexp
    rw [hRdef, hη, num_grid hN0]
    exact F7

/-- Clause II of eq:good (threshold `1` for `J_far`). -/
theorem clauseII_app (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2)
    {Λ : ℝ≥0} (hΛ : ∀ u ∈ Icc (0 : ℝ) T, LipschitzWith Λ (vlasovForce K (f u)))
    {Lf : ℝ≥0} (hLf : ∀ a b, LipschitzWith Lf (flowAt Zf a b)) {P Cr : ℝ}
    (hdrift : ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖(flowAt Zf u t z).2 - z.2‖ ≤ P)
    (hrow : ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖(flowAt Zf u t z).1 - z.1 - (u - t) • z.2‖ ≤ Cr * (u - t) ^ 2) (hCr : 0 ≤ Cr)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hst : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ c₀ * |a - b|)
    {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (μ : Measure (Phase d))
    [IsProbabilityMeasure μ] {N : ℕ} {e κ K₀ r₀ δ H M D Cm : ℝ}
    (hR : ShiftRegime d e κ K₀ r₀ δ N H M) (hκ : 0 < κ) (hr₀1 : r₀ ≤ 1) (hα0 : 0 ≤ alpha d e)
    (hsmall : (Λ : ℝ) * ((t - max (t - H) 0) / k) ^ 2 ≤ 1 / 8) (hCm : 0 ≤ Cm)
    (hmean : ∀ y, ∫ x, Jfar H (alpha d e) r₀ Zf t y x ∂μ ≤
      Cm * ((max K₀ 0 / Real.log 2 * Real.log N + 1) * H))
    (F1 : 8 * P + 4 * Cr + 13 ≤ (N : ℝ) ^ ((max K₀ 0 + 1) * alpha d e + 3))
    (F2 : 2 * (N : ℝ) ^ (-(δ / 3) - κ) + 144 * (k : ℝ) * (max K₀ 0 / Real.log 2 * Real.log N + 1) *
      (N : ℝ) ^ (-(3 : ℝ)) ≤ (N : ℝ) ^ (-(δ / 4)))
    (F5 : 1 / 2 + 2 * (max K₀ 0 / Real.log 2 * Real.log N + 1) * (N : ℝ) ^ (-δ - κ) +
      5 * (1 + 6 * c₀) * Lf * d * (max K₀ 0 / Real.log 2 * Real.log N + 1) *
        (N : ℝ) ^ (-(3 : ℝ)) ≤ 1)
    (F6 : 4 * Cm * (max K₀ 0 / Real.log 2 * Real.log N + 1) * (N : ℝ) ^ (-κ) ≤ 1 / 4)
    (F8 : (N : ℝ) * (2 * (N : ℝ) ^ ((max K₀ 0 + 1) * alpha d e + 3 +
        ((max K₀ 0 + 1) * (alpha d e + 2) + 4)) + 3) ^ (2 * d) *
      Real.exp (-(1 / 4) / (2 * (max K₀ 0 / Real.log 2 * Real.log N + 1) * (N : ℝ) ^ (-δ - κ))) ≤
        (N : ℝ) ^ (-D) / 2)
    (src : Finset (Fin N)) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∃ y, (1 : ℝ) <
      ∑ k ∈ src, Jfar H (alpha d e) r₀ Zf t y (Z k) / ((N : ℝ) - 1)} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D) / 2) := by
  obtain ⟨hN2, -, -, hδ0, -, hMK, hMH, hHκ, -, hδM, -, hH2⟩ := hR
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hMK
  have hH : 0 < H := hM.trans_le hMH
  have hH1 : H ≤ 1 := hHκ.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
  have hat : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  set α := alpha d e
  set p := max K₀ 0 + 1 with hp
  set S := max K₀ 0 / Real.log 2 * Real.log N + 1 with hS
  have hS1 : 1 ≤ S := by
    have : 0 ≤ max K₀ 0 / Real.log 2 := div_nonneg (le_max_right _ _) (Real.log_pos
      (by norm_num)).le
    have := Real.log_nonneg hN1
    nlinarith
  set R := (N : ℝ) ^ (p * α + 3) with hRdef
  set η := (N : ℝ) ^ (-(p * (α + 2) + 4)) with hη
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hdrift 0 ⟨le_rfl, T.2⟩ 0 ⟨le_rfl, T.2⟩ 0)
  set Λg := S * (5 * (1 + 6 * c₀) * ((N : ℝ) ^ p) ^ (α + 2)) with hΛg
  have hΛg0 : 0 ≤ Λg := by positivity
  set εJ := H ^ 2 + S * (72 * k * ((N : ℝ) ^ p) ^ α / R) with hεJ
  -- the bound `J_far/(N-1) ≤ 2 S N^{-δ-κ}`
  have hHM : H * M ^ (-α) ≤ (N : ℝ) * (N : ℝ) ^ (-δ - κ) := by
    have e : (N : ℝ) ^ (-κ) = (N : ℝ) ^ (-1 + δ) * ((N : ℝ) * (N : ℝ) ^ (-δ - κ)) := by
      conv_rhs => rw [show (N : ℝ) * (N : ℝ) ^ (-δ - κ) = (N : ℝ) ^ (1 + (-δ - κ)) by
        rw [Real.rpow_add hN0, Real.rpow_one]]
      rw [← Real.rpow_add hN0]; ring_nf
    have h1 : (N : ℝ) ^ (-1 + δ) * (H * M ^ (-α)) ≤
        (N : ℝ) ^ (-1 + δ) * ((N : ℝ) * (N : ℝ) ^ (-δ - κ)) := by
      rw [← e, ← mul_assoc]; exact hδM
    exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos hN0 _)
  have hJB : ∀ y x, Jfar H α r₀ Zf t y x / ((N : ℝ) - 1) ≤
      2 * S * (N : ℝ) ^ (-δ - κ) := by
    intro y x
    have h1 := Jfar_le (r₀ := r₀) hN1 hM hMK hMH hα0 Zf ht.1 y x
    have h2 : H ^ (-α) ≤ M ^ (-α) := Real.rpow_le_rpow_of_nonpos hM hMH (by linarith)
    have h3 : Jfar H α r₀ Zf t y x ≤ S * ((N : ℝ) * (N : ℝ) ^ (-δ - κ)) := by
      refine h1.trans ?_
      calc H * (S * H ^ (-α)) = S * (H * H ^ (-α)) := by ring
        _ ≤ S * (H * M ^ (-α)) := by gcongr
        _ ≤ _ := by gcongr
    have hn1 : (0 : ℝ) < N - 1 := by linarith
    rw [div_le_iff₀ hn1]
    have : 0 ≤ S * (N : ℝ) ^ (-δ - κ) := by positivity
    nlinarith
  refine clause_final μ src (Jfar H α r₀ Zf t)
    (continuous_timeInt₂ hfc (gFar H α r₀) (continuous_gFar₂ hH) _ t)
    (fun y x => intervalIntegral.integral_nonneg hat fun w _ => gFar_nonneg _ _ _ _ _)
    (B := 2 * S * (N : ℝ) ^ (-δ - κ)) (mJ := Cm * (S * H)) (Lj := H * (Λg * Lf))
    (εJ := εJ) (R := R) (η := η) (b := 1)
    hN2 (by positivity) hJB hmean (by positivity)
    (fun y y' x => timeInt_lip hfc hLf (gFar H α r₀) (continuous_gFar₂ hH) hΛg0
      (fun y₁ y₂ y'' => gFar_lip_fst hc₀ hst hN1 hδ0.le hM hMK hMH hH1 hα0 hr₀1 y₁ y₂ y'')
      hH.le ht.1 y y' x) (by positivity) (by positivity)
    (fun y x hyx => Jfar_far_le hZ hfc hΛ ht hk hdrift hrow hCr hN1 hM hMK hMH hH1 hα0 hr₀1
      hsmall (by linarith) y x hyx) (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · -- hb1
    have e : 2 * εJ = 2 * H ^ 2 + 144 * (k : ℝ) * S * ((N : ℝ) ^ p) ^ α / R := by
      rw [hεJ]; ring
    rw [e, mul_div_assoc, hRdef, num_far hN0 p α]
    have : (N : ℝ) ^ (-(δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    linarith
  · -- hb2
    have hLj : (N : ℝ) * (H * (Λg * Lf) * (d * η)) ≤
        5 * (1 + 6 * c₀) * Lf * d * S * (N : ℝ) ^ (-(3 : ℝ)) := by
      have h1 : (N : ℝ) * (H * (Λg * Lf) * (d * η)) ≤ (N : ℝ) * (1 * (Λg * Lf) * (d * η)) := by
        gcongr
      refine h1.trans (le_of_eq ?_)
      rw [hΛg, hη, ← num_lip hN0 p α]; ring
    linarith
  · -- hm'
    have h1 : Cm * (S * H) ≤ Cm * (S * (N : ℝ) ^ (-κ)) := by gcongr
    calc 4 * (Cm * (S * H)) ≤ 4 * (Cm * (S * (N : ℝ) ^ (-κ))) := by linarith
      _ = 4 * Cm * S * (N : ℝ) ^ (-κ) := by ring
      _ ≤ 1 / 4 := F6
  · -- hexp
    rw [hRdef, hη, num_grid hN0]
    exact F8

end Flow

section Assembly

/-- **S2 (eq:good, l.1925-1958).** For any source set, the complement of the good event has
(outer) probability `O_D(N^{-D})` under `f_t^{⊗N}`, uniformly in `t`, the regime and `src`. -/
theorem shift_good (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ D : ℝ, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N),
      densAtN f t N {Z | ¬ GoodEvent 1 e r₀ δ H M Zf t src Z} ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  intro δ hδ0 hδ1 D
  have hd : 2 ≤ d := by omega
  have hsd : s < (d : ℝ) - 1 := by
    have := KineticRiesz.LaneA.one_add_lt_of_eqRange hrange; linarith
  obtain ⟨Λ, -, hΛ, -⟩ := KineticRiesz.LaneA.weightedCharSol_force_lip_bdd hd hKreg hK hsd hw hf
  obtain ⟨-, hfc, -, -⟩ := LemFieldderAux.flowAt_regular hd hKreg hs0 hK hrange hw hf hZ
  obtain ⟨-, ⟨Lf, hLf⟩, ⟨P, -, hdrift⟩⟩ :=
    LemFieldderAux.flowAt_inv_lip_drift hd hKreg hs0 hK hrange hw hf hZ
  obtain ⟨Cr, hCr0, hrow⟩ := LemFieldderAux.flowAt_row hd hKreg hs0 hK hrange hw hf hZ
  have hrow' : ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖(flowAt Zf u t z).1 - z.1 - (u - t) • z.2‖ ≤ Cr * (u - t) ^ 2 :=
    fun u hu t ht z => (hrow u hu t ht z).2
  obtain ⟨c₀, hc₀, hst⟩ := smoothTransition_lip
  obtain ⟨CJ, hCJ, hJdiv⟩ := Jmaj_div_clause hd hKreg hs0 hK hrange hw hf hZ e K₀
  obtain ⟨Cm, hCm, hmean⟩ := mean_clauses hd hKreg hs0 hK hrange hw hf hZ e
  have hr₀1 : r₀ ≤ 1 := by
    obtain ⟨n₀, h⟩ := hr₀d
    rw [h]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.2 (Nat.cast_nonneg _))
  have hα0 : 0 ≤ alpha d e := by linarith
  set k : ℕ := ⌈8 * (Λ : ℝ) * (T : ℝ) ^ 2⌉₊ + 1 with hkdef
  have hk0 : 0 < k := Nat.succ_pos _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkΛ : 8 * (Λ : ℝ) * (T : ℝ) ^ 2 ≤ k := by
    rw [hkdef]; push_cast; linarith [Nat.le_ceil (8 * (Λ : ℝ) * (T : ℝ) ^ 2)]
  have hA : 0 ≤ max K₀ 0 / Real.log 2 :=
    div_nonneg (le_max_right _ _) (Real.log_pos (by norm_num)).le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (good_asym (δ := δ) (κ := κ) (D := D)
    (A := max K₀ 0 / Real.log 2) (CJ := CJ) (Cm := Cm) (cf := 144 * (k : ℝ))
    (cl := 5 * (1 + 6 * c₀) * Lf * d) (Rmin := 8 * P + 4 * Cr + 13)
    (a₁ := (max K₀ 0 + 1) * alpha d e + 3) (a₂ := (max K₀ 0 + 1) * (alpha d e + 2) + 4)
    d hδ0 hδ1 hκ hA hCJ hCm (by positivity) (by positivity) (by positivity) (by positivity))
  refine ⟨1, N₀, fun N hN H M hR t ht src => ?_⟩
  obtain ⟨F1, F2, F3, F4, F5, F6, F7, F8⟩ := hN₀ N hN
  haveI := isProbabilityMeasure_densAt hf₀ hf ht
  have hN2 : (2 : ℝ) ≤ N := hR.1
  have hMK : (N : ℝ) ^ (-K₀) ≤ M := hR.2.2.2.2.2.1
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hMK
  have hH : 0 < H := hM.trans_le hR.2.2.2.2.2.2.1
  have hsmall : (Λ : ℝ) * ((t - max (t - H) 0) / k) ^ 2 ≤ 1 / 8 := by
    have h0 : 0 ≤ t - max (t - H) 0 := by have := max_le (by linarith : t - H ≤ t) ht.1; linarith
    have h1 : t - max (t - H) 0 ≤ T := by have := le_max_right (t - H) 0; linarith [ht.2]
    have hkpos : (0 : ℝ) < k := by linarith
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have hT2 : (t - max (t - H) 0) ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith [Λ.coe_nonneg, mul_le_mul_of_nonneg_left hT2 Λ.coe_nonneg]
  have hI := clauseI_app hZ hfc hΛ hLf hdrift hrow' hCr0 hc₀ hst hk0 ht (densAt f t) hR hκ hr₀1
    hα0 hsmall hCJ hCm (fun y x => hJdiv κ r₀ δ N H M hκ.le hR t ht y x)
    (fun y => (hmean κ K₀ r₀ δ N H M hR hr₀1 t ht y).1) F1 F2 F3 F4 F7 src
  have hII := clauseII_app hZ hfc hΛ hLf hdrift hrow' hCr0 hc₀ hst hk0 ht (densAt f t) hR hκ hr₀1
    hα0 hsmall hCm (fun y => (hmean κ K₀ r₀ δ N H M hR hr₀1 t ht y).2) F1 F2 F5 F6 F8 src
  have hsub : {Z : Config d N | ¬ GoodEvent 1 e r₀ δ H M Zf t src Z} ⊆
      {Z | ∃ y, (N : ℝ) ^ (-(δ / 4)) <
        ∑ k ∈ src, Jmaj N δ H (alpha d e) M r₀ Zf t y (Z k) / ((N : ℝ) - 1)} ∪
      {Z | ∃ y, (1 : ℝ) < ∑ k ∈ src, Jfar H (alpha d e) r₀ Zf t y (Z k) / ((N : ℝ) - 1)} := by
    intro Z hZ'
    rw [Set.mem_ofPred_eq, GoodEvent, not_and_or] at hZ'
    rcases hZ' with h | h
    · left
      push Not at h
      obtain ⟨y, hy⟩ := h
      refine ⟨y, ?_⟩
      rw [one_mul, Finset.mul_sum] at hy
      simpa only [inv_mul_eq_div] using hy
    · right
      push Not at h
      obtain ⟨y, hy⟩ := h
      refine ⟨y, ?_⟩
      rw [Finset.mul_sum] at hy
      simpa only [inv_mul_eq_div] using hy
  unfold densAtN
  calc Measure.pi (fun _ : Fin N => densAt f t) {Z | ¬ GoodEvent 1 e r₀ δ H M Zf t src Z}
      ≤ Measure.pi (fun _ : Fin N => densAt f t) _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-D) / 2) + ENNReal.ofReal ((N : ℝ) ^ (-D) / 2) :=
        add_le_add hI hII
    _ = ENNReal.ofReal (1 * (N : ℝ) ^ (-D)) := by
        have : 0 ≤ (N : ℝ) ^ (-D) / 2 := by positivity
        rw [← ENNReal.ofReal_add this this]; congr 1; ring

end Assembly

end KineticRiesz.Impl.LaneC.ShiftsAux
