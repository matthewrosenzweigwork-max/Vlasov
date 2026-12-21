module

public import KineticRiesz.Impl.LaneC.ShiftsAdd
public import KineticRiesz.Impl.LaneC.ShiftsPointwise
public import KineticRiesz.Impl.LaneC.LemFieldderMean

/-!
# S3 (eq:UD, l.1959-1984): the value bound `|U_i^{ij}| ≤ C` on the good event

* U1 `Ksharp_norm_le`: `|K♮(z,z')| ≤ C(1 + g + g_far)` (scales `L ≤ H` are dominated by the fast
  term of `g` since `L^{-α} ≤ H L^{-α-1}`; scales `L > H` by `g_far`, l.1969-1974).
* U2 `mean_norm_le`: `|∫ f_u(y) K♮(z,y) dy| ≤ C`, from `H|K♮| ≤ C g` and `∫ g f_u ≤ C H` (eq:J).
* U3 `Ushift_norm_le`: on `GoodEvent a` (`a ≤ 2`), `|U| ≤ C`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Basic consequences of the regime. -/
theorem regime_basic {e κ K₀ r₀ δ N H M : ℝ} (hκ : 0 < κ) (hR : ShiftRegime d e κ K₀ r₀ δ N H M) :
    2 ≤ N ∧ 0 < M ∧ 0 < H ∧ M ≤ H ∧ H ≤ 1 ∧ 0 < δ ∧ H ^ 2 ≤ N ^ (-(δ / 4)) ∧
      N ^ (-(δ / 4)) ≤ 1 := by
  obtain ⟨hN, -, -, hδ, -, hMK, hMH, hHk, -, -, -, hH2⟩ := hR
  have hN0 : 0 < N := by linarith
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hMK
  have hN1 : 1 ≤ N := by linarith
  refine ⟨hN, hM, hM.trans_le hMH, hMH, hHk.trans (Real.rpow_le_one_of_one_le_of_nonpos hN1
    (by linarith)), hδ, hH2.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)),
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)⟩

/-- `g_far` as a finite sum. -/
theorem gFar_eq_sum {H α r₀ : ℝ} {n : ℕ} (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) ≤ H)
    (z z' : Phase d) :
    gFar H α r₀ z z' = ∑ m ∈ Finset.range n, if H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀
      then ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) else 0 := by
  unfold gFar
  refine tsum_eq_sum fun m hm => ?_
  have hmn : n ≤ m := by simpa using hm
  rw [if_neg]
  exact fun h => absurd h.1 (not_lt.2 (hn m hmn))

theorem continuous_gFar₂ {H α r₀ : ℝ} (hH : 0 < H) :
    Continuous fun p : Phase d × Phase d => gFar H α r₀ p.1 p.2 := by
  obtain ⟨n, hn⟩ := LemFieldderAux.exists_dyadic_bound hH
  have : (fun p : Phase d × Phase d => gFar H α r₀ p.1 p.2) = fun p =>
      ∑ m ∈ Finset.range n, if H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀
      then ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (p.1.1 - p.2.1) else 0 :=
    funext fun p => gFar_eq_sum (fun m hm => (hn m hm).le) p.1 p.2
  rw [this]
  refine continuous_finsetSum _ fun m _ => ?_
  split_ifs
  · exact continuous_const.mul ((continuous_posMaj _).comp (by fun_prop))
  · exact continuous_const

theorem continuous_gMaj_comp {N δ H α M r₀ : ℝ} (hM : 0 < M) {a b : ℝ → Phase d}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun r => gMaj N δ H α M r₀ (a r) (b r) := by
  have h := (continuous_gMaj₂ (d := d) (N := N) (δ := δ) (H := H) (α := α) (M := M) (r₀ := r₀)
    hM).comp (ha.prodMk hb)
  refine h.congr fun r => ?_
  simp only [Function.comp_apply]

theorem continuous_gFar_comp {H α r₀ : ℝ} (hH : 0 < H) {a b : ℝ → Phase d}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun r => gFar H α r₀ (a r) (b r) := by
  have h := (continuous_gFar₂ (d := d) (H := H) (α := α) (r₀ := r₀) hH).comp (ha.prodMk hb)
  refine h.congr fun r => ?_
  simp only [Function.comp_apply]

/-- **U1.** `|K♮(z,z')| ≤ C(1 + g + g_far)`. -/
theorem Ksharp_norm_le (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K)
    (hχ : IsRadialCutoff χ) {α r₀ : ℝ} (hαs : 1 + s ≤ α) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N δ H M : ℝ, 0 < N → 0 < M → M ≤ H → ∀ z z' : Phase d,
      ‖Ksharp K χ r₀ M N δ H α z z'‖ ≤
        C * (1 + gMaj N δ H α M r₀ z z' + gFar H α r₀ z z') := by
  obtain ⟨B, hB0, hB⟩ := LemFieldderAux.Kfar_bdd_lip hd hs hKreg hK hχ hr₀
  obtain ⟨A, hA0, hA⟩ := Kr_quant hd hs hKreg hK hχ hαs hr₀
  refine ⟨B + A + 1, by positivity, fun N δ H M hN hM hMH z z' => ?_⟩
  have hH : 0 < H := hM.trans_le hMH
  obtain ⟨n, hn⟩ := LemFieldderAux.exists_dyadic_bound hM
  set S := (Finset.range n).filter
    (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hS
  set y := z.1 - z'.1 with hy
  set p := z.2 - z'.2 with hp
  have hLm : ∀ m : ℕ, 0 < (2 : ℝ) ^ (-(m : ℝ)) := fun m => by positivity
  have hδm : ∀ m : ℕ, 0 < deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) := fun m => by
    unfold deltaL; have := hLm m; positivity
  -- representation
  have hrep : Ksharp K χ r₀ M N δ H α z z' = Kfar K χ r₀ y +
      ∑ m ∈ S, (1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)) •
        Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y := by
    rw [LemFieldderAux.Ksharp_eq_sum K χ r₀ N δ H α hn, hS, Finset.sum_filter]
  set gt : ℕ → ℝ := fun m => posMaj ((2 : ℝ) ^ (-(m : ℝ))) y *
      (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) * fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p +
        ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
          bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p) with hgt
  set ft : ℕ → ℝ := fun m => if H < (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀
      then ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) y else 0 with hft
  have hgt0 : ∀ m, 0 ≤ gt m := fun m => by
    have := posMaj_nonneg ((2 : ℝ) ^ (-(m : ℝ))) y
    have := fastMaj_nonneg (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p
    have := bandMaj_nonneg (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) p
    have := hLm m; have := inv_pos.2 (hδm m)
    simp only [hgt]; positivity
  have hft0 : ∀ m, 0 ≤ ft m := fun m => by
    simp only [hft]; split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (hLm m).le _) (posMaj_nonneg _ _)
    · exact le_rfl
  have hgrep : gMaj N δ H α M r₀ z z' = H + ∑ m ∈ S, gt m := by
    simp only [hgt]
    rw [gMaj_eq_sum N δ H α r₀ hn z z']
  have hfrep : gFar H α r₀ z z' = ∑ m ∈ Finset.range n, ft m := by
    simp only [hft]
    exact gFar_eq_sum (fun m hm => (hn m hm).le.trans hMH) z z'
  -- termwise
  have hterm : ∀ m ∈ S, ‖(1 - χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • p)) •
      Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y‖ ≤ A * gt m + A * ft m := by
    intro m hm
    set L := (2 : ℝ) ^ (-(m : ℝ)) with hL
    set δL := deltaL N δ H α L with hδL
    have hmr : L ≤ r₀ := (Finset.mem_filter.1 hm).2.2
    obtain ⟨q1, -, q3⟩ := hA L (hLm m) hmr y
    have hχ1 := PairFlow.radialCutoff_mem_Icc hχ (δL⁻¹ • p)
    have h1χ : |1 - χ (δL⁻¹ • p)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hχ1.1, hχ1.2]
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hyv : ‖y‖ < L / 2 ∨ 2 * L < ‖y‖
    · rw [(q3 hyv).1, norm_zero, mul_zero]
      exact add_nonneg (mul_nonneg hA0 (hgt0 m)) (mul_nonneg hA0 (hft0 m))
    push Not at hyv
    have hpos : posMaj L y = 1 := posMaj_eq_one (hLm m) hyv.2
    by_cases hLH : H < L
    · have hf : ft m = L ^ (-α) := by
        simp only [hft, ← hL, hpos, mul_one]
        exact if_pos (⟨hLH, hmr⟩ : H < L ∧ L ≤ r₀)
      rw [hf]
      calc |1 - χ (δL⁻¹ • p)| * ‖Kr K χ L y‖ ≤ 1 * (A * L ^ (-α)) :=
            mul_le_mul h1χ q1 (norm_nonneg _) zero_le_one
        _ ≤ A * gt m + A * L ^ (-α) := by
            rw [one_mul]; linarith [mul_nonneg hA0 (hgt0 m)]
    · push Not at hLH
      by_cases hpv : ‖p‖ < δL
      · have hlt : ‖δL⁻¹ • p‖ < 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hδm m)),
            inv_mul_lt_iff₀ (hδm m)]; linarith
        rw [hχ.2.2.2.1 _ hlt, sub_self, abs_zero, zero_mul]
        exact add_nonneg (mul_nonneg hA0 (hgt0 m)) (mul_nonneg hA0 (hft0 m))
      push Not at hpv
      have hfast : fastMaj δL p = 1 := fastMaj_eq_one (hδm m) hpv
      have hLα : L ^ (-α) ≤ H * L ^ (-α - 1) := by
        have : L ^ (-α) = L * L ^ (-α - 1) := by
          have e : L ^ ((1 : ℝ) + (-α - 1)) = L ^ (1 : ℝ) * L ^ (-α - 1) := Real.rpow_add (hLm m) _ _
          rw [Real.rpow_one, show (1 : ℝ) + (-α - 1) = -α by ring] at e
          exact e
        rw [this]; exact mul_le_mul_of_nonneg_right hLH (Real.rpow_nonneg (hLm m).le _)
      have hgL : H * L ^ (-α - 1) ≤ gt m := by
        simp only [hgt, ← hL, ← hδL, hpos, hfast, one_mul, mul_one]
        have := bandMaj_nonneg δL p
        have := Real.rpow_nonneg (hLm m).le (-α)
        have := inv_pos.2 (hδm m)
        have : 0 ≤ L ^ (-α) * δL⁻¹ * bandMaj δL p := by positivity
        linarith
      calc |1 - χ (δL⁻¹ • p)| * ‖Kr K χ L y‖ ≤ 1 * (A * L ^ (-α)) :=
            mul_le_mul h1χ q1 (norm_nonneg _) zero_le_one
        _ ≤ A * gt m + A * ft m := by
            rw [one_mul]
            nlinarith [mul_le_mul_of_nonneg_left (hLα.trans hgL) hA0, mul_nonneg hA0 (hft0 m)]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hSsub : ∑ m ∈ S, ft m ≤ ∑ m ∈ Finset.range n, ft m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => hft0 m
  have hGS := Finset.sum_nonneg fun m (_ : m ∈ S) => hgt0 m
  have hFS := Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) => hft0 m
  rw [hrep, hgrep, hfrep]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (hB y y).1 ((norm_sum_le _ _).trans hsum)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hSsub hA0, mul_nonneg hB0 hGS, mul_nonneg hB0 hFS,
    mul_nonneg hA0 hH.le, mul_nonneg hB0 hH.le]

/-- **U2.** The subtracted mean is bounded: `|∫ f_u(y) K♮(z,y) dy| ≤ C`, uniformly over the regime. -/
theorem mean_norm_le (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K)
    (hχ : IsRadialCutoff χ) {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hf : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ N H M : ℝ), ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ u ∈ Icc (0 : ℝ) T, ∀ z : Phase d,
        ‖∫ y, f u y • Ksharp K χ r₀ M N δ H (alpha d e) z y‖ ≤ C := by
  obtain ⟨C1, hC1, hp⟩ := Ksharp_pointwise_le hd hs hKreg hK hχ hαs hr₀
  obtain ⟨C2, hC2, hcl⟩ := gMaj_clauses hd hw e hf
  refine ⟨C1 * C2, by positivity, fun κ K₀ δ N H M hR u hu z => ?_⟩
  have hN : 0 < N := by linarith [hR.1]
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hR.2.2.2.2.2.1
  have hH : 0 < H := hM.trans_le hR.2.2.2.2.2.2.1
  obtain ⟨-, -, hint, -, -, hle⟩ := hcl κ K₀ r₀ δ N H M hR u
  have hb : ∀ y, ‖f u y • Ksharp K χ r₀ M N δ H (alpha d e) z y‖ ≤
      (C1 / H) * (gMaj N δ H (alpha d e) M r₀ z y * f u y) := fun y => by
    have h := hp N δ H M hN hH hM z y
    have h1 : H * ‖Ksharp K χ r₀ M N δ H (alpha d e) z y‖ ≤ C1 * gMaj N δ H (alpha d e) M r₀ z y := by
      have := norm_nonneg (fderiv ℝ (fun x => Ksharp K χ r₀ M N δ H (alpha d e) (x, z.2) y) z.1)
      have := norm_nonneg (fderiv ℝ (fun v => Ksharp K χ r₀ M N δ H (alpha d e) (z.1, v) y) z.2)
      nlinarith
    have hfy := hf.nonneg u hu y
    rw [norm_smul, Real.norm_of_nonneg hfy]
    have : ‖Ksharp K χ r₀ M N δ H (alpha d e) z y‖ ≤ C1 / H * gMaj N δ H (alpha d e) M r₀ z y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hH]; linarith
    calc f u y * ‖Ksharp K χ r₀ M N δ H (alpha d e) z y‖
        ≤ f u y * (C1 / H * gMaj N δ H (alpha d e) M r₀ z y) := mul_le_mul_of_nonneg_left this hfy
      _ = C1 / H * (gMaj N δ H (alpha d e) M r₀ z y * f u y) := by ring
  refine (norm_integral_le_of_norm_le ((hint u hu z).const_mul (C1 / H)) (ae_of_all _ hb)).trans ?_
  rw [integral_const_mul]
  calc C1 / H * ∫ y, gMaj N δ H (alpha d e) M r₀ z y * f u y ≤ C1 / H * (C2 * H) :=
        mul_le_mul_of_nonneg_left (hle u hu z) (by positivity)
    _ = C1 * C2 := by field_simp

/-- **U1 + U2.** `|L♮_u(z,z')| ≤ C(1 + g + g_far)`. -/
theorem Lsharp_norm_le (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K)
    (hχ : IsRadialCutoff χ) {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hf : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ N H M : ℝ), ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ u ∈ Icc (0 : ℝ) T, ∀ z z' : Phase d,
        ‖Lsharp K χ r₀ M N δ H (alpha d e) (f u) z z'‖ ≤
          C * (1 + gMaj N δ H (alpha d e) M r₀ z z' + gFar H (alpha d e) r₀ z z') := by
  obtain ⟨C1, hC1, h1⟩ := Ksharp_norm_le hd hs hKreg hK hχ hαs hr₀
  obtain ⟨C2, hC2, h2⟩ := mean_norm_le hd hs hKreg hK hχ hαs hr₀ hw hf
  refine ⟨C1 + C2, by positivity, fun κ K₀ δ N H M hR u hu z z' => ?_⟩
  have hN : 0 < N := by linarith [hR.1]
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hR.2.2.2.2.2.1
  have hMH : M ≤ H := hR.2.2.2.2.2.2.1
  have hH : 0 < H := hM.trans_le hMH
  have hg := gMaj_nonneg (α := alpha d e) (δ := δ) (r₀ := r₀) hN hH.le hM z z'
  have hgf := gFar_nonneg H (alpha d e) r₀ z z'
  unfold Lsharp
  refine (norm_sub_le _ _).trans ?_
  have a1 := h1 N δ H M hN hM hMH z z'
  have a2 := h2 κ K₀ δ N H M hR u hu z
  nlinarith

/-- U3, pointwise in time: `|B_i^{ij}(r)| ≤ (N-1)⁻¹ Σ_{k∈src} C(1 + g + g_far)` along the flow. -/
theorem Bfield_norm_le_of {K : Pos d → Pos d} {χ : Pos d → ℝ} {r₀ M δ H α C1 : ℝ}
    {f : ℝ → Phase d → ℝ} {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (hN1 : 1 < (N : ℝ)) (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (t r : ℝ)
    (hC1 : 0 ≤ C1) (hg0 : ∀ z z' : Phase d, 0 ≤ gMaj N δ H α M r₀ z z')
    (hL : ∀ z z' : Phase d, ‖Lsharp K χ r₀ M N δ H α (f r) z z'‖ ≤
      C1 * (1 + gMaj N δ H α M r₀ z z' + gFar H α r₀ z z')) :
    ‖Bfield K χ r₀ M δ H α f Zf src Z i j t r‖ ≤ ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src,
      C1 * (1 + gMaj N δ H α M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k)) +
        gFar H α r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k))) := by
  have hN : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  unfold Bfield
  rw [norm_smul, Real.norm_of_nonneg hN]
  refine mul_le_mul_of_nonneg_left ?_ hN
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => hL _ _).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ?_
  have h1 := hg0 (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k))
  have h2 := gFar_nonneg H α r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k))
  exact mul_nonneg hC1 (by linarith)

/-- U3, time integral and arithmetic of the good event. -/
theorem integral_bnd_le {N : ℕ} (src : Finset (Fin N)) (G F : Fin N → ℝ → ℝ)
    (hGc : ∀ k, Continuous (G k)) (hFc : ∀ k, Continuous (F k)) {C1 t0 t H a x : ℝ}
    (hC1 : 0 ≤ C1) (ht0t : t0 ≤ t) (htt0 : t - t0 ≤ H) (hH1 : H ≤ 1) (hN2 : 2 ≤ (N : ℝ))
    (ha : a ≤ 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (e1 : ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, (∫ r in t0..t, G k r) ≤ a * x)
    (e2 : ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, (∫ r in t0..t, F k r) ≤ a) :
    ∫ r in t0..t, ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, C1 * (1 + G k r + F k r) ≤ 6 * C1 := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hc : ∀ k, Continuous fun r => C1 * (1 + G k r + F k r) := fun k => by
    have := hGc k; have := hFc k; fun_prop
  have hint : ∫ r in t0..t, ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, C1 * (1 + G k r + F k r) =
      ((N : ℝ) - 1)⁻¹ * (C1 * (src.card * (t - t0)) + C1 * ∑ k ∈ src, (∫ r in t0..t, G k r) +
        C1 * ∑ k ∈ src, (∫ r in t0..t, F k r)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum fun k _ =>
      (hc k).intervalIntegrable _ _]
    congr 1
    rw [Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul C1 _, ← Finset.mul_sum,
      ← mul_add, ← mul_add]
    congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have i1 : IntervalIntegrable (fun r => 1 + G k r) volume t0 t :=
      (continuous_const.add (hGc k)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun r => F k r) volume t0 t := (hFc k).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun r => G k r) volume t0 t := (hGc k).intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume t0 t := intervalIntegrable_const
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add i4 i3,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    push_cast; ring
  rw [hint, mul_add, mul_add]
  have hcard : ((src.card : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ src).trans (by simp)
  have hk1 : ((N : ℝ) - 1)⁻¹ * (C1 * (src.card * (t - t0))) ≤ 2 * C1 := by
    have h : ((N : ℝ) - 1)⁻¹ * ↑src.card ≤ 2 := by
      rw [inv_mul_le_iff₀ hN1]; linarith
    have h0 : 0 ≤ t - t0 := by linarith
    have h00 : 0 ≤ ((N : ℝ) - 1)⁻¹ * ↑src.card := by positivity
    have : ((N : ℝ) - 1)⁻¹ * ↑src.card * (t - t0) ≤ 2 := by nlinarith
    calc ((N : ℝ) - 1)⁻¹ * (C1 * (src.card * (t - t0)))
        = C1 * (((N : ℝ) - 1)⁻¹ * ↑src.card * (t - t0)) := by ring
      _ ≤ C1 * 2 := mul_le_mul_of_nonneg_left this hC1
      _ = 2 * C1 := by ring
  have hk2 : a * x ≤ 2 := by rcases le_or_gt 0 a with h | h <;> nlinarith
  have q1 : ((N : ℝ) - 1)⁻¹ * (C1 * ∑ k ∈ src, (∫ r in t0..t, G k r)) ≤ 2 * C1 := by
    rw [mul_left_comm]; nlinarith
  have q2 : ((N : ℝ) - 1)⁻¹ * (C1 * ∑ k ∈ src, (∫ r in t0..t, F k r)) ≤ 2 * C1 := by
    rw [mul_left_comm]; nlinarith
  linarith

/-- **U3 (eq:UD, `|U| ≤ C`, l.1969-1974).** On the good event (slack `a ≤ 2`), `|U_i^{ij}| ≤ C`. -/
theorem Ushift_norm_le (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K) (hr : EqRange d s)
    (hχ : IsRadialCutoff χ) {e r₀ : ℝ} (hαs : 1 + s ≤ alpha d e) (hr₀ : 0 < r₀)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (hf : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ K₀ δ H M : ℝ) (N : ℕ), 0 < κ → ShiftRegime d e κ K₀ r₀ δ N H M →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ src : Finset (Fin N), ∀ a ≤ (2 : ℝ), ∀ Z : Config d N,
      GoodEvent a e r₀ δ H M Zf t src Z → ∀ i j : Fin N,
      ‖Ushift K χ r₀ M δ H (alpha d e) f Zf src Z i j t‖ ≤ C := by
  obtain ⟨C1, hC1, hL⟩ := Lsharp_norm_le hd hs hKreg hK hχ hαs hr₀ hw hf
  obtain ⟨-, hfc, -, -⟩ := LemFieldderAux.flowAt_regular hd hKreg hs hK hr hw hf hZ
  refine ⟨6 * C1, by positivity, fun κ K₀ δ H M N hκ hR t ht src a ha Z hG i j => ?_⟩
  obtain ⟨hN2, hM, hH, hMH, hH1, hδ, -, hNδ1⟩ := regime_basic hκ hR
  have hN0 : (0 : ℝ) < N := by linarith
  have ht0t : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have htt0 : t - max (t - H) 0 ≤ H := by linarith [le_max_left (t - H) 0]
  have hzc : ∀ y : Phase d, Continuous fun r : ℝ => flowAt Zf r t y := fun y =>
    hfc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hpt : ∀ r ∈ Ioc (max (t - H) 0) t,
      ‖(1 - (t - r) / H) • Bfield K χ r₀ M δ H (alpha d e) f Zf src Z i j t r‖ ≤
      ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, C1 * (1 +
        gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k)) +
        gFar H (alpha d e) r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k))) := by
    intro r hr
    have hrT : r ∈ Icc (0 : ℝ) T :=
      ⟨(le_max_right _ _).trans hr.1.le, hr.2.trans ht.2⟩
    have hc : |1 - (t - r) / H| ≤ 1 := by
      have h1 : 0 ≤ (t - r) / H := div_nonneg (by linarith [hr.2]) hH.le
      have h2 : (t - r) / H ≤ 1 := by
        rw [div_le_one hH]; linarith [hr.1, le_max_left (t - H) 0]
      rw [abs_le]; constructor <;> linarith
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
    exact Bfield_norm_le_of Zf (by linarith) src Z i j t r hC1.le
      (fun z z' => gMaj_nonneg hN0 hH.le hM z z') (hL κ K₀ δ N H M hR r hrT)
  have hGk : ∀ k, Continuous fun r =>
      gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k)) := fun k =>
    continuous_gMaj_comp hM (hzc (Z i)) (hzc (Z k))
  have hFk : ∀ k, Continuous fun r =>
      gFar H (alpha d e) r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k)) := fun k =>
    continuous_gFar_comp hH (hzc (Z i)) (hzc (Z k))
  have hbc : Continuous fun r => ((N : ℝ) - 1)⁻¹ * ∑ k ∈ src, C1 * (1 +
        gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k)) +
        gFar H (alpha d e) r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k))) :=
    continuous_const.mul (continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_const.add (hGk k)).add (hFk k)))
  have hU := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht0t (ae_of_all _ hpt)
    (hbc.intervalIntegrable _ _)
  refine hU.trans ?_
  exact integral_bnd_le src
    (fun k r => gMaj N δ H (alpha d e) M r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k)))
    (fun k r => gFar H (alpha d e) r₀ (flowAt Zf r t (Z i)) (flowAt Zf r t (Z k)))
    hGk hFk hC1.le ht0t htt0 hH1 hN2 ha (Real.rpow_nonneg hN0.le _) hNδ1 (hG.1 (Z i)) (hG.2 (Z i))

end KineticRiesz.Impl.LaneC.ShiftsAux
