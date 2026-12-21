module

public import KineticRiesz.Impl.LaneC.ShiftsWeight
public import KineticRiesz.Impl.LaneC.ShiftsPointwise

/-!
# S1d (eq:J, l.1894, l.1908-1911): `∫ |K - K♮| ω² ≤ C M^ρ`

For dyadic `r₀ = 2^{-n₀}` and `y ≠ 0`, `K - K♮` is the finite sum of the pieces `K_L` with `L < M`
plus `χ(p/δ_L) K_L` for `M ≤ L ≤ r₀`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.ShiftsAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents Metric
open scoped ENNReal NNReal

variable {d : ℕ}

theorem two_div_dyadic (m : ℕ) :
    (2 : ℝ) / (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)))⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), inv_inv, Real.rpow_natCast,
    Real.rpow_natCast, pow_succ]
  field_simp

theorem dyadic_le_iff (m n₀ : ℕ) :
    (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-(n₀ : ℝ)) ↔ n₀ ≤ m := by
  rw [Real.rpow_le_rpow_left_iff (by norm_num), neg_le_neg_iff, Nat.cast_le]

/-- Telescoping of the dyadic pieces (`y ≠ 0`, `r₀ = 2^{-n₀}`, `2·2^{-m₁} < |y|`, `n₀ ≤ m₁`). -/
theorem Kfar_add_sum_Kr {K : Pos d → Pos d} {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {y : Pos d}
    (hy : y ≠ 0) {n₀ m₁ : ℕ} (hnm : n₀ ≤ m₁) (hm₁ : 2 * (2 : ℝ) ^ (-(m₁ : ℝ)) < ‖y‖) :
    Kfar K χ ((2 : ℝ) ^ (-(n₀ : ℝ))) y + ∑ m ∈ Finset.range m₁,
      (if n₀ ≤ m then Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y else 0) = K y := by
  set g : ℕ → ℝ := fun m => χ (((2 : ℝ) ^ (-(m : ℝ)))⁻¹ • y) with hg
  have hKr : ∀ m : ℕ, Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y = (g m - g (m + 1)) • K y := fun m => by
    simp only [Kr, if_neg hy, hg, two_div_dyadic, Nat.cast_add, Nat.cast_one]
  have htel : ∀ k : ℕ, n₀ ≤ k → ∑ m ∈ Finset.range k,
      (if n₀ ≤ m then Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y else 0) = (g n₀ - g k) • K y := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [sub_self, zero_smul]
      exact Finset.sum_eq_zero fun m hm => if_neg (by simpa using hm)
    | succ k hk ih =>
      rw [Finset.sum_range_succ, ih, if_pos hk, hKr, ← add_smul]
      congr 1; ring
  have hgm : g m₁ = 0 := by
    refine hχ.2.2.2.2 _ ?_
    have h2 : 0 < (2 : ℝ) ^ (-(m₁ : ℝ)) := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, ← div_eq_inv_mul, lt_div_iff₀ h2]
    linarith
  rw [htel m₁ hnm, hgm, sub_zero]
  simp only [Kfar, if_neg hy, hg, ← add_smul]
  rw [sub_add_cancel, one_smul]

/-- `K - K♮` as a finite sum of dyadic pieces (`y ≠ 0`, `r₀ = 2^{-n₀}`). -/
theorem K_sub_Ksharp_eq {K : Pos d → Pos d} {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) (n₀ : ℕ)
    {M : ℝ} {n : ℕ} (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) (N δ H α : ℝ)
    (z z' : Phase d) (hy : z.1 - z'.1 ≠ 0) :
    ∃ m₁ : ℕ, K (z.1 - z'.1) - Ksharp K χ ((2 : ℝ) ^ (-(n₀ : ℝ))) M N δ H α z z' =
      ∑ m ∈ Finset.range m₁, (if n₀ ≤ m then
        (if M ≤ (2 : ℝ) ^ (-(m : ℝ)) then
          χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (z.2 - z'.2)) else 1) •
          Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) else 0) := by
  have hy0 : 0 < ‖z.1 - z'.1‖ / 2 := by have := norm_pos_iff.2 hy; positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hy0 (by norm_num : (1 / 2 : ℝ) < 1)
  set m₁ := max (max n₀ n) k
  have hk' : (2 : ℝ) ^ (-(m₁ : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
    (dyadic_le_iff m₁ k).2 (le_max_right _ _)
  have hk2 : (2 : ℝ) ^ (-(k : ℝ)) = (1 / 2) ^ k := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div_pow, one_div]
  have hm₁ : 2 * (2 : ℝ) ^ (-(m₁ : ℝ)) < ‖z.1 - z'.1‖ := by
    rw [hk2] at hk'; linarith
  refine ⟨m₁, ?_⟩
  have hnm : n₀ ≤ m₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnm' : n ≤ m₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  rw [LemFieldderAux.Ksharp_eq_sum K χ _ N δ H α hn z z']
  rw [Finset.sum_subset (Finset.range_subset_range.2 hnm') fun m _ hm => ?_]
  swap
  · have : n ≤ m := by simpa using hm
    exact if_neg fun h => absurd h.1 (not_le.2 (hn m this))
  conv_lhs => rw [← Kfar_add_sum_Kr (K := K) hχ hy hnm hm₁]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases ha : n₀ ≤ m <;> by_cases hb : M ≤ (2 : ℝ) ^ (-(m : ℝ))
  · rw [if_pos ha, if_pos ⟨hb, (dyadic_le_iff m n₀).2 ha⟩, if_pos ha, if_pos hb, sub_smul, one_smul,
      sub_sub_cancel]
  · rw [if_pos ha, if_neg fun h => hb h.1, if_pos ha, if_neg hb, sub_zero, one_smul]
  · rw [if_neg ha, if_neg fun h => ha ((dyadic_le_iff m n₀).1 h.2), if_neg ha, sub_zero]
  · rw [if_neg ha, if_neg fun h => ha ((dyadic_le_iff m n₀).1 h.2), if_neg ha, sub_zero]

/-- Dyadic sums over `L ≤ M` with positive exponent: `∑ (2^{-m})^q ≤ M^q/(1-2^{-q})`. -/
theorem dyadic_sum_pos_le {q : ℝ} (hq : 0 < q) {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m ∈ S, (2 : ℝ) ^ (-(m : ℝ)) ≤ M) :
    ∑ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ q ≤ M ^ q / (1 - (2 : ℝ) ^ (-q)) := by
  have hx1 : (2 : ℝ) ^ (-q) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · rw [hS0, Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg hM.le _) (by linarith)
  set K := S.min' hne
  have hK : (2 : ℝ) ^ (-(K : ℝ)) ≤ M := hS K (S.min'_mem hne)
  have hterm : ∀ m ∈ S, ((2 : ℝ) ^ (-(m : ℝ))) ^ q =
      ((2 : ℝ) ^ (-(K : ℝ))) ^ q * ((2 : ℝ) ^ (-((m - K : ℕ) : ℝ))) ^ q := fun m hm => by
    have hKm : K ≤ m := S.min'_le m hm
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_add (by norm_num),
      Nat.cast_sub hKm]
    ring_nf
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hinj : ∀ a ∈ S, ∀ b ∈ S, a - K = b - K → a = b := fun a ha b hb h => by
    have := S.min'_le a ha; have := S.min'_le b hb; omega
  have hsum : ∑ m ∈ S, ((2 : ℝ) ^ (-((m - K : ℕ) : ℝ))) ^ q =
      ∑ j ∈ S.image (fun m => m - K), ((2 : ℝ) ^ (-(j : ℝ))) ^ q :=
    (Finset.sum_image (f := fun j : ℕ => ((2 : ℝ) ^ (-(j : ℝ))) ^ q) hinj).symm
  rw [hsum, div_eq_mul_one_div]
  have hK0 : 0 < (2 : ℝ) ^ (-(K : ℝ)) := by positivity
  calc ((2 : ℝ) ^ (-(K : ℝ))) ^ q * ∑ j ∈ S.image (fun m => m - K), ((2 : ℝ) ^ (-(j : ℝ))) ^ q
      ≤ ((2 : ℝ) ^ (-(K : ℝ))) ^ q * (1 / (1 - (2 : ℝ) ^ (-q))) :=
        mul_le_mul_of_nonneg_left (dyadic_sum_pos hq _) (by positivity)
    _ ≤ M ^ q * (1 / (1 - (2 : ℝ) ^ (-q))) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hK0.le hK hq.le)
          (by have : 0 < 1 - (2 : ℝ) ^ (-q) := by linarith
              positivity)

theorem chi_scale_eq {L c : ℝ} (hL : 0 < L) (α A : ℝ) :
    L ^ (-α) * A * (3 * L) ^ d * (2 * (c * L ^ (-α))) ^ d =
      A * 6 ^ d * c ^ d * L ^ ((d : ℝ) - α - α * d) := by
  set u := L ^ (-α) with hu
  have h1 : u ^ d = L ^ (-α * d) := by rw [hu, ← Real.rpow_mul_natCast hL.le]
  have h3 : u * L ^ d * u ^ d = L ^ ((d : ℝ) - α - α * d) := by
    rw [h1, ← Real.rpow_natCast L d, hu, ← Real.rpow_add hL, ← Real.rpow_add hL]; ring_nf
  have h4 : u * A * (3 * L) ^ d * (2 * (c * u)) ^ d = A * 6 ^ d * c ^ d * (u * L ^ d * u ^ d) := by
    rw [show (6 : ℝ) ^ d = 3 ^ d * 2 ^ d by rw [← mul_pow]; norm_num]; ring
  rw [h4, h3]

theorem pos_scale_eq {L : ℝ} (hL : 0 < L) (α B : ℝ) :
    L ^ (-α) * B * (3 * L) ^ d = B * 3 ^ d * L ^ ((d : ℝ) - α) := by
  have : L ^ (-α) * L ^ d = L ^ ((d : ℝ) - α) := by
    rw [← Real.rpow_natCast L d, ← Real.rpow_add hL]; ring_nf
  rw [mul_pow, ← this]; ring

/-- Position ball and velocity cutoff `χ(δ⁻¹ ·)`: `∫⁻ c·posMaj_L·χ(δ⁻¹(v₀-v')) ω_a² ≤ c·A(3L)^d(2δ)^d`. -/
theorem lintegral_posChi_le {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {w : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (a c L δL : ℝ) (x₀ v₀ : Pos d), 0 ≤ c → 0 < L → 0 < δL →
      ∫⁻ z' : Phase d, ENNReal.ofReal (c * posMaj L (x₀ - z'.1) * χ (δL⁻¹ • (v₀ - z'.2))) *
          ENNReal.ofReal (shearWeight w a z') ≤
        ENNReal.ofReal (c * A * (3 * L) ^ d * (2 * δL) ^ d) := by
  obtain ⟨Bw, hBw, hb⟩ := lintegral_posvel_shearWeight_le hw
  set V := volume (ball (0 : Pos d) 1)
  have hV : V ≠ ∞ := measure_ball_lt_top.ne
  have hχc : Continuous χ := hχ.1.continuous
  refine ⟨Bw.toReal * V.toReal * V.toReal, by positivity, fun a c L δL x₀ v₀ hc hL hδ => ?_⟩
  have hFm : Measurable fun x : Pos d => ENNReal.ofReal (posMaj L (x₀ - x)) :=
    ENNReal.measurable_ofReal.comp ((continuous_posMaj L).measurable.comp (by fun_prop))
  have hGm : Measurable fun v : Pos d => ENNReal.ofReal (χ (δL⁻¹ • (v₀ - v))) :=
    ENNReal.measurable_ofReal.comp (hχc.measurable.comp (by fun_prop))
  have hball : ∫⁻ x, ENNReal.ofReal (posMaj L (x₀ - x)) ≤ ENNReal.ofReal ((3 * L) ^ d) * V :=
    lintegral_le_ball (c := x₀) (by positivity) (fun x => posMaj_le_one L _) fun x hx =>
      (posMaj_eq_zero hL (by rw [norm_sub_rev]; exact hx.le)).le
  have hballv : ∫⁻ v, ENNReal.ofReal (χ (δL⁻¹ • (v₀ - v))) ≤ ENNReal.ofReal ((2 * δL) ^ d) * V :=
    lintegral_le_ball (c := v₀) (by positivity)
      (fun v => (PairFlow.radialCutoff_mem_Icc hχ _).2) fun v hv => by
        refine (hχ.2.2.2.2 _ ?_).le
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ), norm_sub_rev, ← div_eq_inv_mul,
          lt_div_iff₀ hδ]
        linarith
  calc ∫⁻ z' : Phase d, ENNReal.ofReal (c * posMaj L (x₀ - z'.1) * χ (δL⁻¹ • (v₀ - z'.2))) *
          ENNReal.ofReal (shearWeight w a z')
        = ENNReal.ofReal c * ∫⁻ z' : Phase d, ENNReal.ofReal (posMaj L (x₀ - z'.1)) *
            ENNReal.ofReal (χ (δL⁻¹ • (v₀ - z'.2))) * ENNReal.ofReal (shearWeight w a z') := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z' => ?_
          rw [ENNReal.ofReal_mul (by have := posMaj_nonneg L (x₀ - z'.1); positivity),
            ENNReal.ofReal_mul hc]
          ring
    _ ≤ ENNReal.ofReal c * (Bw * ((ENNReal.ofReal ((3 * L) ^ d) * V) *
            (ENNReal.ofReal ((2 * δL) ^ d) * V))) :=
          mul_le_mul' le_rfl ((hb a _ _ hFm hGm).trans
            (mul_le_mul' le_rfl (mul_le_mul' hball hballv)))
    _ = ENNReal.ofReal (c * (Bw.toReal * V.toReal * V.toReal) * (3 * L) ^ d * (2 * δL) ^ d) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hBw,
            ENNReal.ofReal_toReal hV]
          ring

/-- **eq:J, `∫ |K - K♮| ω_a² ≤ C M^ρ` (l.1894, l.1908-1911)**, in `ℝ≥0∞`, uniformly in `a` and `z`,
for dyadic `r₀ = 2^{-n₀}` and `κ ≥ 0`. -/
theorem Kdiff_lintegral_le (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K)
    (hχ : IsRadialCutoff χ) (e : ℝ) (hαs : 1 + s ≤ alpha d e) {w : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) (n₀ : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K₀ δ N H M : ℝ),
      ShiftRegime d e κ K₀ ((2 : ℝ) ^ (-(n₀ : ℝ))) δ N H M → ∀ (a : ℝ) (z : Phase d),
      ∫⁻ z', ‖K (z.1 - z'.1) - Ksharp K χ ((2 : ℝ) ^ (-(n₀ : ℝ))) M N δ H (alpha d e) z z'‖ₑ *
        ENNReal.ofReal (shearWeight w a z') ≤ ENNReal.ofReal (C * M ^ rho d e) := by
  have hr₀ : 0 < (2 : ℝ) ^ (-(n₀ : ℝ)) := by positivity
  set α := alpha d e with hα
  obtain ⟨A, hA0, hA⟩ := Kr_quant hd hs hKreg hK hχ hαs hr₀
  obtain ⟨A₁, hA₁, h₁⟩ := lintegral_posMaj_le hd hw
  obtain ⟨A₃, hA₃, h₃⟩ := lintegral_posChi_le hχ hw
  set ρ := rho d e with hρ
  set q₃ : ℝ := (d : ℝ) - α - α * d with hq₃d
  refine ⟨A * A₁ * 3 ^ d * |1 / (1 - (2 : ℝ) ^ (-ρ))| +
    A * A₃ * 6 ^ d * |1 / (1 - (2 : ℝ) ^ q₃)|, by positivity, ?_⟩
  intro K₀ δ N H M hR a z
  obtain ⟨hN1, hρ1, hρα, hδ0, hδ1, hMK, hMH, hHκ, hMr, hδM, hreg, hH2⟩ := hR
  have hρd : ρ = (d : ℝ) - α := rfl
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hρpos : 0 < ρ := by linarith
  have hα0 : 0 < α := by
    by_contra h
    push Not at h
    have : α * ((d : ℝ) - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    linarith
  have hq₃ : q₃ < 0 := by
    have : q₃ = ρ - α * ((d : ℝ) - 1) - α := by rw [hq₃d, hρd]; ring
    linarith
  have hN : 0 < N := by linarith
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hMK
  have hH : 0 < H := hM.trans_le hMH
  have hc : 0 < N ^ (-1 + δ) * H := by positivity
  have hcM : (N ^ (-1 + δ) * H) * M ^ (-α) ≤ 1 :=
    hδM.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  obtain ⟨n, hn⟩ := LemFieldderAux.exists_dyadic_bound hM
  have hLm : ∀ m : ℕ, 0 < (2 : ℝ) ^ (-(m : ℝ)) := fun m => by positivity
  have hδm : ∀ m : ℕ, deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) =
      (N ^ (-1 + δ) * H) * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) := fun m => rfl
  have hδpos : ∀ m : ℕ, 0 < deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) := fun m => by
    rw [hδm]; have := hLm m; positivity
  have hχ01 := PairFlow.radialCutoff_mem_Icc hχ
  have hχc : Continuous χ := hχ.1.continuous
  -- the majorant coefficients
  let r : ℕ → Phase d → ℝ := fun m z' => if n₀ ≤ m then
    (if M ≤ (2 : ℝ) ^ (-(m : ℝ)) then
      A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1) *
        χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (z.2 - z'.2))
    else A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1)) else 0
  have hr0 : ∀ m z', 0 ≤ r m z' := fun m z' => by
    have := hLm m; have := posMaj_nonneg ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1)
    have := (hχ01 ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (z.2 - z'.2))).1
    simp only [r]; split_ifs <;> positivity
  have hrc : ∀ m, Continuous (r m) := fun m => by
    simp only [r]
    split_ifs
    · exact (continuous_const.mul ((continuous_posMaj _).comp
        (continuous_const.sub continuous_fst))).mul (hχc.comp (by fun_prop))
    · exact continuous_const.mul ((continuous_posMaj _).comp (continuous_const.sub continuous_fst))
    · exact continuous_const
  have hKrle : ∀ m : ℕ, n₀ ≤ m → ∀ y : Pos d, ‖Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) y‖ ≤
      A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) y := fun m hm y => by
    obtain ⟨q1, -, q3⟩ := hA _ (hLm m) ((dyadic_le_iff m n₀).2 hm) y
    by_cases hy : ‖y‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℝ))
    · rw [posMaj_eq_one (hLm m) hy, mul_one]; exact q1
    · push Not at hy
      rw [(q3 (Or.inr hy)).1, norm_zero]
      have := posMaj_nonneg ((2 : ℝ) ^ (-(m : ℝ))) y; have := hLm m; positivity
  -- pointwise bound off the null set `z'.1 = z.1`
  have hpt : ∀ z' : Phase d, z'.1 ≠ z.1 →
      ‖K (z.1 - z'.1) - Ksharp K χ ((2 : ℝ) ^ (-(n₀ : ℝ))) M N δ H α z z'‖ₑ *
        ENNReal.ofReal (shearWeight w a z') ≤
      ∑' m, ENNReal.ofReal (r m z') * ENNReal.ofReal (shearWeight w a z') := by
    intro z' hz'
    obtain ⟨m₁, heq⟩ := K_sub_Ksharp_eq (K := K) hχ n₀ hn N δ H α z z'
      (sub_ne_zero.2 (Ne.symm hz'))
    have hnorm : ‖K (z.1 - z'.1) - Ksharp K χ ((2 : ℝ) ^ (-(n₀ : ℝ))) M N δ H α z z'‖ ≤
        ∑ m ∈ Finset.range m₁, r m z' := by
      rw [heq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      simp only [r]
      split_ifs with ha hb
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 _).1]
        calc χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (z.2 - z'.2)) *
              ‖Kr K χ ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1)‖
            ≤ χ ((deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ • (z.2 - z'.2)) *
              (A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * posMaj ((2 : ℝ) ^ (-(m : ℝ))) (z.1 - z'.1)) :=
              mul_le_mul_of_nonneg_left (hKrle m ha _) (hχ01 _).1
          _ = _ := by ring
      · rw [one_smul]; exact hKrle m ha _
      · rw [norm_zero]
    calc _ = ENNReal.ofReal ‖K (z.1 - z'.1) - Ksharp K χ ((2 : ℝ) ^ (-(n₀ : ℝ))) M N δ H α z z'‖ *
            ENNReal.ofReal (shearWeight w a z') := by rw [ofReal_norm]
      _ ≤ ENNReal.ofReal (∑ m ∈ Finset.range m₁, r m z') * ENNReal.ofReal (shearWeight w a z') :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hnorm) le_rfl
      _ = (∑ m ∈ Finset.range m₁, ENNReal.ofReal (r m z')) *
            ENNReal.ofReal (shearWeight w a z') := by
          rw [ENNReal.ofReal_sum_of_nonneg fun m _ => hr0 m z']
      _ ≤ (∑' m, ENNReal.ofReal (r m z')) * ENNReal.ofReal (shearWeight w a z') :=
          mul_le_mul' (ENNReal.sum_le_tsum _) le_rfl
      _ = _ := ENNReal.tsum_mul_right.symm
  have hnull : ∀ᵐ z' : Phase d, z'.1 ≠ z.1 := by
    have : Nontrivial (Pos d) := by
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      infer_instance
    have hset : {z' : Phase d | ¬ z'.1 ≠ z.1} = ({z.1} : Set (Pos d)) ×ˢ (univ : Set (Pos d)) := by
      ext z'; simp
    rw [ae_iff, hset, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have hωm : Measurable fun z' : Phase d => ENNReal.ofReal (shearWeight w a z') :=
    measurable_shearWeight hw a
  -- termwise integrals
  let β : ℕ → ℝ := fun m =>
    (if n₀ ≤ m ∧ M ≤ (2 : ℝ) ^ (-(m : ℝ)) then
      A * A₃ * 6 ^ d * (N ^ (-1 + δ) * H) ^ d * ((2 : ℝ) ^ (-(m : ℝ))) ^ q₃ else 0) +
    (if n₀ ≤ m ∧ ¬ M ≤ (2 : ℝ) ^ (-(m : ℝ)) then
      A * A₁ * 3 ^ d * ((2 : ℝ) ^ (-(m : ℝ))) ^ ρ else 0)
  have hβ : ∀ m, ∫⁻ z', ENNReal.ofReal (r m z') * ENNReal.ofReal (shearWeight w a z') ≤
      ENNReal.ofReal (β m) := fun m => by
    have hL := hLm m
    simp only [r, β]
    by_cases ha : n₀ ≤ m <;> by_cases hb : M ≤ (2 : ℝ) ^ (-(m : ℝ))
    · simp only [ha, hb, and_self, not_true_eq_false, and_false, ite_true, ite_false, add_zero]
      refine (h₃ a _ _ _ z.1 z.2 (by positivity) hL (hδpos m)).trans (le_of_eq ?_)
      congr 1
      rw [hδm, show A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * A₃ * (3 * (2 : ℝ) ^ (-(m : ℝ))) ^ d *
          (2 * (N ^ (-1 + δ) * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α))) ^ d =
          ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (A * A₃) * (3 * (2 : ℝ) ^ (-(m : ℝ))) ^ d *
          (2 * (N ^ (-1 + δ) * H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α))) ^ d by ring,
        chi_scale_eq hL]
    · simp only [ha, hb, and_false, not_false_eq_true, and_self, ite_true, ite_false, zero_add]
      refine (h₁ a _ _ z.1 (by positivity) hL).trans (le_of_eq ?_)
      congr 1
      rw [show A * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * A₁ * (3 * (2 : ℝ) ^ (-(m : ℝ))) ^ d =
          ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (A * A₁) * (3 * (2 : ℝ) ^ (-(m : ℝ))) ^ d by ring,
        pos_scale_eq hL, hρd]
    · simp [ha]
    · simp [ha]
  -- sum of the termwise bounds
  have hβsum : ∀ k : ℕ, ∑ m ∈ Finset.range k, β m ≤
      (A * A₁ * 3 ^ d * |1 / (1 - (2 : ℝ) ^ (-ρ))| +
        A * A₃ * 6 ^ d * |1 / (1 - (2 : ℝ) ^ q₃)|) * M ^ ρ := by
    intro k
    simp only [β]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have s1 := dyadic_sum_neg hq₃ hM ((Finset.range k).filter
      fun m => n₀ ≤ m ∧ M ≤ (2 : ℝ) ^ (-(m : ℝ))) fun m hm => (Finset.mem_filter.1 hm).2.2
    have s2 := dyadic_sum_pos_le hρpos hM ((Finset.range k).filter
      fun m => n₀ ≤ m ∧ ¬ M ≤ (2 : ℝ) ^ (-(m : ℝ))) fun m hm =>
        (not_le.1 (Finset.mem_filter.1 hm).2.2).le
    have hMq : (N ^ (-1 + δ) * H) ^ d * M ^ q₃ ≤ M ^ ρ := by
      have e1 : M ^ q₃ = (M ^ (-α)) ^ d * M ^ ρ := by
        rw [← Real.rpow_mul_natCast hM.le, ← Real.rpow_add hM, hq₃d, hρd]; ring_nf
      rw [e1, ← mul_assoc, ← mul_pow]
      have h0 : 0 ≤ N ^ (-1 + δ) * H * M ^ (-α) := by positivity
      calc (N ^ (-1 + δ) * H * M ^ (-α)) ^ d * M ^ ρ ≤ 1 * M ^ ρ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ h0 hcM) (Real.rpow_nonneg hM.le _)
        _ = M ^ ρ := one_mul _
    have k1 : A * A₃ * 6 ^ d * (N ^ (-1 + δ) * H) ^ d * ∑ m ∈ (Finset.range k).filter
        (fun m => n₀ ≤ m ∧ M ≤ (2 : ℝ) ^ (-(m : ℝ))), ((2 : ℝ) ^ (-(m : ℝ))) ^ q₃ ≤
        A * A₃ * 6 ^ d * |1 / (1 - (2 : ℝ) ^ q₃)| * M ^ ρ := by
      calc _ ≤ A * A₃ * 6 ^ d * (N ^ (-1 + δ) * H) ^ d * (M ^ q₃ * |1 / (1 - (2 : ℝ) ^ q₃)|) := by
            refine mul_le_mul_of_nonneg_left (s1.trans ?_) (by positivity)
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hM.le _)
        _ = A * A₃ * 6 ^ d * |1 / (1 - (2 : ℝ) ^ q₃)| * ((N ^ (-1 + δ) * H) ^ d * M ^ q₃) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hMq (by positivity)
    have k2 : A * A₁ * 3 ^ d * ∑ m ∈ (Finset.range k).filter
        (fun m => n₀ ≤ m ∧ ¬ M ≤ (2 : ℝ) ^ (-(m : ℝ))), ((2 : ℝ) ^ (-(m : ℝ))) ^ ρ ≤
        A * A₁ * 3 ^ d * |1 / (1 - (2 : ℝ) ^ (-ρ))| * M ^ ρ := by
      calc _ ≤ A * A₁ * 3 ^ d * (M ^ ρ * |1 / (1 - (2 : ℝ) ^ (-ρ))|) := by
            refine mul_le_mul_of_nonneg_left (s2.trans ?_) (by positivity)
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hM.le _)
        _ = _ := by ring
    nlinarith
  calc ∫⁻ z', ‖K (z.1 - z'.1) - Ksharp K χ ((2 : ℝ) ^ (-(n₀ : ℝ))) M N δ H α z z'‖ₑ *
        ENNReal.ofReal (shearWeight w a z')
      ≤ ∫⁻ z', ∑' m, ENNReal.ofReal (r m z') * ENNReal.ofReal (shearWeight w a z') :=
        lintegral_mono_ae (hnull.mono fun z' hz' => hpt z' hz')
    _ = ∑' m, ∫⁻ z', ENNReal.ofReal (r m z') * ENNReal.ofReal (shearWeight w a z') :=
        lintegral_tsum fun m =>
          ((ENNReal.measurable_ofReal.comp (hrc m).measurable).mul hωm).aemeasurable
    _ ≤ ∑' m, ENNReal.ofReal (β m) := ENNReal.tsum_le_tsum hβ
    _ ≤ _ := by
        refine ENNReal.tsum_le_of_sum_range_le fun k => ?_
        have hβ0 : ∀ m, 0 ≤ β m := fun m => by
          have := hLm m
          simp only [β]
          split_ifs <;> positivity
        rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => hβ0 m]
        exact ENNReal.ofReal_le_ofReal (hβsum k)

/-- **eq:J, `∫ |K - K♮| ω_t² ≤ C M^ρ` with integrability** (the shift_J clause). -/
theorem Kdiff_clause (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (hK : KernelBounds s CK K)
    (hχ : IsRadialCutoff χ) (e : ℝ) (hαs : 1 + s ≤ alpha d e) {w : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) (n₀ : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K₀ δ N H M : ℝ),
      ShiftRegime d e κ K₀ ((2 : ℝ) ^ (-(n₀ : ℝ))) δ N H M → ∀ (t : ℝ) (z : Phase d),
      Integrable (fun z' =>
        ‖K (z.1 - z'.1) - Ksharp K χ ((2 : ℝ) ^ (-(n₀ : ℝ))) M N δ H (alpha d e) z z'‖ *
          shearWeight w t z') ∧
      ∫ z', ‖K (z.1 - z'.1) - Ksharp K χ ((2 : ℝ) ^ (-(n₀ : ℝ))) M N δ H (alpha d e) z z'‖ *
          shearWeight w t z' ≤ C * M ^ rho d e := by
  obtain ⟨C0, hC0, hb⟩ := Kdiff_lintegral_le hd hs hKreg hK hχ e hαs hw n₀ hκ
  refine ⟨C0 + 1, by positivity, fun K₀ δ N H M hR t z => ?_⟩
  have hN : 0 < N := by linarith [hR.1]
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hR.2.2.2.2.2.1
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hKreg.continuousOn
  have hKs : Continuous fun p : Phase d × Phase d =>
      Ksharp K χ ((2 : ℝ) ^ (-(n₀ : ℝ))) M N δ H (alpha d e) p.1 p.2 :=
    (LemFieldderAux.Ksharp_contDiff hχ hKreg (by positivity) hM N δ H (alpha d e)).continuous
  have hω : Continuous fun z' : Phase d => shearWeight w t z' := by
    unfold shearWeight; exact hw.2.1.continuous.comp (by fun_prop)
  have hmeas : AEStronglyMeasurable (fun z' : Phase d =>
      ‖K (z.1 - z'.1) - Ksharp K χ ((2 : ℝ) ^ (-(n₀ : ℝ))) M N δ H (alpha d e) z z'‖ *
        shearWeight w t z') := by
    refine (Measurable.mul ?_ hω.measurable).aestronglyMeasurable
    refine Measurable.norm (Measurable.sub ?_ ?_)
    · exact hKm.comp (measurable_const.sub measurable_fst)
    · exact (hKs.comp (continuous_const.prodMk continuous_id)).measurable
  have hMρ : 0 ≤ M ^ rho d e := Real.rpow_nonneg hM.le _
  obtain ⟨h1, h2⟩ := integrable_integral_le (fun z' => mul_nonneg (norm_nonneg _) (hw.1 _).le)
    hmeas (B := C0 * M ^ rho d e) (by positivity) (by
      refine le_trans (le_of_eq (lintegral_congr fun z' => ?_)) (hb K₀ δ N H M hR t z)
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]; rfl)
  exact ⟨h1, h2.trans (by nlinarith)⟩

end KineticRiesz.Impl.LaneC.ShiftsAux
