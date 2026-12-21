module

public import KineticRiesz.Impl.LaneC.LemFieldderWeighted
public import KineticRiesz.Impl.LaneC.ShiftsWeight

/-!
# lem:fieldder, node eq:repeat: position and matrix terms (l.2220-2235)

"A hit on scale `L` at lag `σ` costs `C L^d (L+σ)^{-α}` with this weight by eq:weighted without
displacement": `posMaj_L(x_i(w) - x_k(w)) ≤ 1{|x_k(w) - x_i(w)| ≤ 3L}`, then
`hit_weighted_unshifted` with `y = x_i(w)`, `y' = x_i`, `2r = 3L` (so `r ≤ 1` needs `L ≤ 1/2`)
and `f_t ≤ C ω_t` (`IsWeightedCharSol.weighted`).
Also the constant term: `∫ (1 + |x_i - x_k|^{-α}) f_t(z_k) dz_k ≤ C`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

/-- `f_t ≤ C' ω_t` with `C' ≥ 0`, as an `ℝ≥0∞` bound. -/
theorem f_le_shear {K : Pos d → Pos d} {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ENNReal.ofReal (f t z) ≤ ENNReal.ofReal C' * ENNReal.ofReal (shearWeight w t z) := by
  obtain ⟨Cw, hCw⟩ := hsol.weighted
  refine ⟨max Cw 0, le_max_right _ _, fun t ht z => ?_⟩
  rw [← ENNReal.ofReal_mul (le_max_right _ _)]
  refine ENNReal.ofReal_le_ofReal ((hCw t ht).1 z |>.trans ?_)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le

/-- The constant term of eq:repeat: `∫ (1 + |y' - x|^{-α}) f_t ≤ C`, uniformly in `t`, `y'`. -/
theorem repeat_weight_total (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {α : ℝ} (hα0 : 0 ≤ α)
    (hαd : α < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ y' : Pos d,
      ∫⁻ z, ENNReal.ofReal (1 + ‖y' - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z) ≤ ENNReal.ofReal C := by
  obtain ⟨τ₀, hτ₀, Ch, hCh0, hhit⟩ := hit_weighted_unshifted hd hK2 hs hKb hr hw hsol hZ hα0 hαd
  obtain ⟨C', hC'0, hC'⟩ := f_le_shear hw hsol
  have hWt : ∫⁻ z, ENNReal.ofReal (w z) < ⊤ :=
    (hw.2.2.2.mono' hw.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hw.1 z).le]
        nlinarith [hw.1 z, sq_nonneg ‖z.2‖])).lintegral_lt_top
  set W := (∫⁻ z, ENNReal.ofReal (w z)).toReal with hWdef
  have hW : ∫⁻ z, ENNReal.ofReal (w z) = ENNReal.ofReal W := (ENNReal.ofReal_toReal hWt.ne).symm
  refine ⟨C' * (Ch + 2 * W), by positivity, fun t ht y' => ?_⟩
  have hself : ∀ z, flowAt Z t t z = z := fun z => flowAt_self hZ t z
  set Fh : Phase d → ℝ≥0∞ := fun z => (closedBall y' (2 * 1)).indicator 1 ((flowAt Z t t z).1) *
    ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α)) * ENNReal.ofReal (shearWeight w t z) with hFh
  have hpt : ∀ z, ENNReal.ofReal (1 + ‖y' - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z) ≤
      ENNReal.ofReal C' * (Fh z + 2 * ENNReal.ofReal (shearWeight w t z)) := by
    intro z
    have hf := hC' t ht z
    rw [hFh]; simp only [hself, norm_sub_rev y' z.1]
    by_cases hz : z.1 ∈ closedBall y' (2 * 1)
    · rw [indicator_of_mem hz, Pi.one_apply, one_mul]
      calc ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α)) * ENNReal.ofReal (f t z)
          ≤ ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α)) *
              (ENNReal.ofReal C' * ENNReal.ofReal (shearWeight w t z)) := mul_le_mul' le_rfl hf
        _ = ENNReal.ofReal C' * (ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α)) *
              ENNReal.ofReal (shearWeight w t z)) := by ring
        _ ≤ _ := mul_le_mul' le_rfl le_self_add
    · rw [indicator_of_notMem hz, zero_mul, zero_mul, zero_add]
      have hfar : 2 < ‖z.1 - y'‖ := by
        simp only [mem_closedBall, dist_eq_norm, not_le] at hz; linarith
      have hg : ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α)) ≤ 2 := by
        have : ‖z.1 - y'‖ ^ (-α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        exact (ENNReal.ofReal_le_ofReal (by linarith : 1 + ‖z.1 - y'‖ ^ (-α) ≤ 2)).trans_eq
          (ENNReal.ofReal_ofNat 2)
      calc ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α)) * ENNReal.ofReal (f t z)
          ≤ 2 * (ENNReal.ofReal C' * ENNReal.ofReal (shearWeight w t z)) := mul_le_mul' hg hf
        _ = _ := by ring
  have hshm := measurable_shearWeight hw t
  calc ∫⁻ z, ENNReal.ofReal (1 + ‖y' - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z)
      ≤ ∫⁻ z, ENNReal.ofReal C' * (Fh z + 2 * ENNReal.ofReal (shearWeight w t z)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal C' * ((∫⁻ z, Fh z) + 2 * ∫⁻ z, ENNReal.ofReal (shearWeight w t z)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ (hshm.const_mul 2), lintegral_const_mul _ hshm]
    _ ≤ ENNReal.ofReal C' * (ENNReal.ofReal (Ch * 1 ^ d * (1 + (t - t)) ^ (-α)) +
          2 * ENNReal.ofReal W) := by
        rw [lintegral_shearWeight_eq hw t, hW]
        gcongr
        exact hhit t ht t ht le_rfl (by rw [sub_self]; exact hτ₀.le) y' y' 1 one_pos le_rfl
    _ = ENNReal.ofReal (C' * (Ch + 2 * W)) := by
        rw [sub_self, add_zero, one_pow, mul_one, Real.one_rpow, mul_one,
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add hCh0 (by positivity), ← ENNReal.ofReal_mul hC'0]

/-- `posMaj_L(y) ≤ 1{|y| ≤ 3L}`. -/
theorem posMaj_le_indicator {L : ℝ} (hL : 0 < L) (c X : Pos d) :
    ENNReal.ofReal (posMaj L (c - X)) ≤ (closedBall c (2 * (3 * L / 2))).indicator 1 X := by
  by_cases hX : X ∈ closedBall c (2 * (3 * L / 2))
  · rw [indicator_of_mem hX, Pi.one_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (posMaj_le_one _ _)
  · rw [indicator_of_notMem hX, posMaj_eq_zero hL, ENNReal.ofReal_zero]
    simp only [mem_closedBall, dist_eq_norm, not_le] at hX
    rw [norm_sub_rev]; linarith

/-- eq:repeat, one hit on scale `L ≤ 1/2` at lag `σ = t - w ∈ [0, τ₀]`:
`∫ posMaj_L(x_i(w) - x_k(w)) (1 + |x_i - x_k|^{-α}) f_t(z_k) dz_k ≤ C L^d (L+σ)^{-α}`. -/
theorem repeat_pos_scale (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {α : ℝ} (hα0 : 0 ≤ α)
    (hαd : α < d) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, u ≤ t →
      t - u ≤ τ₀ → ∀ (a : Phase d) (L : ℝ), 0 < L → L ≤ 1 / 2 →
      ∫⁻ z, ENNReal.ofReal (posMaj L ((flowAt Z u t a).1 - (flowAt Z u t z).1)) *
          ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z) ≤
        ENNReal.ofReal (C * L ^ d * (L + (t - u)) ^ (-α)) := by
  obtain ⟨τ₀, hτ₀, Ch, hCh0, hhit⟩ := hit_weighted_unshifted hd hK2 hs hKb hr hw hsol hZ hα0 hαd
  obtain ⟨C', hC'0, hC'⟩ := f_le_shear hw hsol
  refine ⟨τ₀, hτ₀, C' * (Ch * (3 / 2) ^ d), by positivity,
    fun u hu t ht hut hτ a L hL hL2 => ?_⟩
  have hr0 : 0 < 3 * L / 2 := by positivity
  have hr1 : 3 * L / 2 ≤ 1 := by linarith
  calc ∫⁻ z, ENNReal.ofReal (posMaj L ((flowAt Z u t a).1 - (flowAt Z u t z).1)) *
          ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z)
      ≤ ∫⁻ z, ENNReal.ofReal C' * ((closedBall (flowAt Z u t a).1 (2 * (3 * L / 2))).indicator 1
          ((flowAt Z u t z).1) * ENNReal.ofReal (1 + ‖z.1 - a.1‖ ^ (-α)) *
          ENNReal.ofReal (shearWeight w t z)) := by
        refine lintegral_mono fun z => ?_
        rw [norm_sub_rev a.1 z.1]
        calc ENNReal.ofReal (posMaj L ((flowAt Z u t a).1 - (flowAt Z u t z).1)) *
              ENNReal.ofReal (1 + ‖z.1 - a.1‖ ^ (-α)) * ENNReal.ofReal (f t z)
            ≤ (closedBall (flowAt Z u t a).1 (2 * (3 * L / 2))).indicator 1 ((flowAt Z u t z).1) *
              ENNReal.ofReal (1 + ‖z.1 - a.1‖ ^ (-α)) *
              (ENNReal.ofReal C' * ENNReal.ofReal (shearWeight w t z)) :=
              mul_le_mul' (mul_le_mul' (posMaj_le_indicator hL _ _) le_rfl) (hC' t ht z)
          _ = _ := by ring
    _ = ENNReal.ofReal C' * ∫⁻ z, (closedBall (flowAt Z u t a).1 (2 * (3 * L / 2))).indicator 1
          ((flowAt Z u t z).1) * ENNReal.ofReal (1 + ‖z.1 - a.1‖ ^ (-α)) *
          ENNReal.ofReal (shearWeight w t z) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C' *
          ENNReal.ofReal (Ch * (3 * L / 2) ^ d * (3 * L / 2 + (t - u)) ^ (-α)) :=
        mul_le_mul' le_rfl (hhit u hu t ht hut hτ _ a.1 _ hr0 hr1)
    _ ≤ ENNReal.ofReal (C' * (Ch * (3 / 2) ^ d) * L ^ d * (L + (t - u)) ^ (-α)) := by
        rw [← ENNReal.ofReal_mul hC'0]
        refine ENNReal.ofReal_le_ofReal ?_
        have hτ0 : 0 ≤ t - u := by linarith
        have hmono : (3 * L / 2 + (t - u)) ^ (-α) ≤ (L + (t - u)) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        rw [show 3 * L / 2 = 3 / 2 * L by ring, mul_pow]
        have : 0 ≤ C' * (Ch * ((3 / 2) ^ d * L ^ d)) := by positivity
        calc C' * (Ch * ((3 / 2) ^ d * L ^ d) * (3 / 2 * L + (t - u)) ^ (-α))
            = C' * (Ch * ((3 / 2) ^ d * L ^ d)) * (3 * L / 2 + (t - u)) ^ (-α) := by ring_nf
          _ ≤ C' * (Ch * ((3 / 2) ^ d * L ^ d)) * (L + (t - u)) ^ (-α) :=
            mul_le_mul_of_nonneg_left hmono this
          _ = _ := by ring

end KineticRiesz.Impl.LaneC.LemFieldderAux
