module

public import KineticRiesz.Impl.LaneC.LemFieldderRepeatW

/-!
# lem:fieldder, node eq:repeat: the bound at one time `w`, assembled (l.2220-2250)

`repeat_perw`: for `σ = t - w ∈ (0, H]`, `H ≤ τ₀`,
`∫ g'_σ(z_i(w), z_k(w)) (1 + |x_i - x_k|^{-α}) f_t(z_k) dz_k ≤ C (H + σ^{-b})` with `b < 1`.
Uses from the regime only `N ≥ 2`, `N^{-K₀} ≤ M ≤ H ≤ N^{-κ}`, `M ≤ r₀`, `δ_M ≤ N^{-κ}` (so `δ_L ≤ 1`).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

theorem repeat_perw (hd35 : 3 ≤ d ∧ d ≤ 5) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {e κ K₀ r₀ : ℝ}
    (he : e < 1 / 2) (hα1 : 1 < alpha d e) (hκ : 0 < κ) (hr₀2 : r₀ ≤ 1 / 2) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ N H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → H ≤ τ₀ →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, u < t → t - u ≤ H → ∀ a : Phase d,
      ∫⁻ z, ENNReal.ofReal (gPrime N δ H (alpha d e) M r₀ (t - u) (flowAt Z u t a) (flowAt Z u t z)) *
          ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-alpha d e)) * ENNReal.ofReal (f t z) ≤
        ENNReal.ofReal (C * (H + (t - u) ^ (-b))) := by
  have hd3 : 3 ≤ d := hd35.1
  have hd2 : 2 ≤ d := by omega
  have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  set α := alpha d e with hαdef
  have hα0 : 0 ≤ α := by linarith
  have hαd : α < d := by rw [hαdef]; unfold alpha; linarith
  obtain ⟨b, hb0, hb1, hbα, hc⟩ := repeat_exponent hd3 he hα1
  obtain ⟨τp, hτp, Cp, hCp0, hpos⟩ := repeat_pos_scale hd2 hK2 hs hKb hr hw hsol hZ hα0 hαd
  obtain ⟨τb, hτb, Cb, hCb0, hband⟩ := repeat_band_scale hd2 hK2 hs hKb hr hw hsol hZ hα0 hαd
  obtain ⟨C0, hC00, hC0⟩ := repeat_weight_total hd2 hK2 hs hKb hr hw hsol hZ hα0 hαd
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd2 hK2 hs hKb hr hw hsol hZ
  set c := rho d e - α + b with hcdef
  have hq : (2 : ℝ) ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set S := (1 - (2 : ℝ) ^ (-c))⁻¹ with hSdef
  have hS0 : 0 ≤ S := inv_nonneg.2 (by linarith)
  refine ⟨b, hb0.le, hb1, min τp τb, lt_min hτp hτb, C0 + 2 * (Cp + Cb) * S, by positivity,
    fun δ N H M hR hHτ t ht u hu hut hσH a => ?_⟩
  -- regime facts
  have hN2 : 2 ≤ N := hR.1
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hR.2.2.2.2.2.1
  have hMH : M ≤ H := hR.2.2.2.2.2.2.1
  have hHk : H ≤ N ^ (-κ) := hR.2.2.2.2.2.2.2.1
  have hdM : deltaL N δ H α M ≤ N ^ (-κ) := hR.2.2.2.2.2.2.2.2.2.1
  have hNk : N ^ (-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hH : 0 < H := hM.trans_le hMH
  have hH1 : H ≤ 1 := hHk.trans hNk
  set σ := t - u with hσdef
  have hσ : 0 < σ := by linarith
  have hσ1 : σ ≤ 1 := hσH.trans hH1
  have hσp : σ ≤ τp := hσH.trans (hHτ.trans (min_le_left _ _))
  have hσb : σ ≤ τb := hσH.trans (hHτ.trans (min_le_right _ _))
  obtain ⟨n, hn⟩ := exists_dyadic_bound hM
  have hΨ : Continuous (flowAt Z u t) := hfc.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
      Continuous fun q : Phase d => (u, t, q))
  have hGm : Measurable fun z : Phase d => ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add
      ((measurable_const.sub measurable_fst).norm.pow_const _))
  have hFm : Measurable fun z : Phase d => ENNReal.ofReal (f t z) :=
    ENNReal.measurable_ofReal.comp (hsol.regular t ht).1.continuous.measurable
  have hexp := gPrime_lintegral_expand hΨ hGm hFm (flowAt Z u t a) (N := N) (δ := δ) (α := α)
    (r₀ := r₀) (by linarith) hH hσ.le hn
  have hθ0 : 0 ≤ 1 - b / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hθ1 : 1 - b / α ≤ 1 := by have : 0 ≤ b / α := by positivity
                                 linarith
  -- one scale
  have hscale : ∀ m ∈ (Finset.range n).filter
      (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
      ∫⁻ z, ENNReal.ofReal (posMaj ((2 : ℝ) ^ (-(m : ℝ))) ((flowAt Z u t a).1 - (flowAt Z u t z).1) *
          ((σ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) + H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α)) *
              fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))
                ((flowAt Z u t a).2 - (flowAt Z u t z).2) +
            ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
              bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))
                ((flowAt Z u t a).2 - (flowAt Z u t z).2))) *
          ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z) ≤
        ENNReal.ofReal (2 * (Cp + Cb) * σ ^ (-b)) *
          ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ c) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    set L := (2 : ℝ) ^ (-(m : ℝ)) with hLdef
    have hL : 0 < L := by positivity
    have hML : M ≤ L := hm.2.1
    have hL2 : L ≤ 1 / 2 := hm.2.2.trans hr₀2
    set δL := deltaL N δ H α L with hδL
    have hδ0 : 0 < δL := by rw [hδL]; unfold deltaL; positivity
    have hδ1 : δL ≤ 1 := by
      refine le_trans ?_ (hdM.trans hNk)
      rw [hδL]; unfold deltaL
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hM hML (by linarith)) (by positivity)
    have h1 := scale_integral hΨ hGm hFm (flowAt Z u t a) (L := L) (δL := δL)
      (c1 := σ * L ^ (-α - 1) + H * L ^ (-α)) (c2 := L ^ (-α) * δL⁻¹) (by positivity)
      (by positivity)
    refine h1.trans ?_
    have h2 := scale_combine (d := d) hL (by linarith) hδ0 hδ1 hσ hσ1 hH.le hH1 (by linarith)
      hb0.le hbα (by linarith) hCp0 hCb0
      (hpos u hu t ht hut.le hσp a L hL hL2)
      (hband u hu t ht hut hσb a L δL (1 - b / α) hL hδ0 hθ0 hθ1)
    refine h2.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e : (d : ℝ) - 2 * α + b = c := by rw [hcdef]; unfold rho; rw [hαdef]; ring
    rw [e]; ring
  refine hexp.trans ?_
  calc ENNReal.ofReal H * (∫⁻ z, ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z)) +
        ∑ m ∈ (Finset.range n).filter
          (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀), _
      ≤ ENNReal.ofReal H * ENNReal.ofReal C0 + ∑ m ∈ (Finset.range n).filter
          (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
          ENNReal.ofReal (2 * (Cp + Cb) * σ ^ (-b)) *
            ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ c) :=
        add_le_add (mul_le_mul' le_rfl (hC0 t ht a.1)) (Finset.sum_le_sum hscale)
    _ ≤ ENNReal.ofReal H * ENNReal.ofReal C0 + ENNReal.ofReal (2 * (Cp + Cb) * σ ^ (-b)) *
          ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ))) ^ c) := by
        rw [← Finset.mul_sum]
        gcongr
        exact ENNReal.sum_le_tsum _
    _ = ENNReal.ofReal (H * C0 + 2 * (Cp + Cb) * σ ^ (-b) * S) := by
        rw [dyadic_tsum_eq hc, ← ENNReal.ofReal_mul hH.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((C0 + 2 * (Cp + Cb) * S) * (H + σ ^ (-b))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ σ ^ (-b) := by positivity
        have h2 : 0 ≤ 2 * (Cp + Cb) * S := by positivity
        nlinarith [mul_nonneg hC00 h1, mul_nonneg h2 hH.le]

end KineticRiesz.Impl.LaneC.LemFieldderAux
