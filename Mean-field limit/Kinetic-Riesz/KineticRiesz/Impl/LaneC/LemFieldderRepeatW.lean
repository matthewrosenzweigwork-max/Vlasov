module

public import KineticRiesz.Impl.LaneC.LemFieldderRepeatBand2
public import KineticRiesz.Impl.LaneC.LemFieldderRepeatAlg
public import KineticRiesz.Impl.LaneC.LemFieldderMaj

/-!
# lem:fieldder, node eq:repeat: the bound at one time `w` (l.2220-2250)

For `σ = t - w ∈ (0, H]`:
`∫ g'_σ(z_i(w), z_k(w)) (1 + |x_i - x_k|^{-α}) f_t(z_k) dz_k ≤ C (H + σ^{-b})`.
The constant `H` of `g'` gives `H·C` (`repeat_weight_total`); each dyadic scale gives
`≤ C L^{ρ-α+b} σ^{-b}` (`repeat_pos_scale`, `repeat_band_scale`, `pos_alg`, `band_alg`), and
`∑_L L^{ρ-α+b} ≤ (1 - 2^{-(ρ-α+b)})⁻¹`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

/-- One scale of `g'`, split into the position/matrix part and the velocity cutoff part. -/
theorem scale_integral {Ψ : Phase d → Phase d} (hΨ : Continuous Ψ) {G F : Phase d → ℝ≥0∞}
    (hG : Measurable G) (hF : Measurable F) (A : Phase d) {L δL c1 c2 : ℝ} (hc1 : 0 ≤ c1)
    (hc2 : 0 ≤ c2) :
    ∫⁻ z, ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1) * (c1 * fastMaj δL (A.2 - (Ψ z).2) +
        c2 * bandMaj δL (A.2 - (Ψ z).2))) * G z * F z ≤
      ENNReal.ofReal c1 * (∫⁻ z, ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1)) * G z * F z) +
      ENNReal.ofReal c2 * ∫⁻ z, ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1)) *
        ENNReal.ofReal (bandMaj δL (A.2 - (Ψ z).2)) * G z * F z := by
  have hpc : Continuous fun z => posMaj L (A.1 - (Ψ z).1) :=
    (contDiff_posMaj (n := 0)).continuous.comp (continuous_const.sub (continuous_fst.comp hΨ))
  have hm : Measurable fun z => ENNReal.ofReal c1 *
      (ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1)) * G z * F z) :=
    ((ENNReal.measurable_ofReal.comp hpc.measurable).mul hG |>.mul hF).const_mul _
  have hpt : ∀ z, ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1) * (c1 * fastMaj δL (A.2 - (Ψ z).2) +
      c2 * bandMaj δL (A.2 - (Ψ z).2))) * G z * F z ≤
      ENNReal.ofReal c1 * (ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1)) * G z * F z) +
      ENNReal.ofReal c2 * (ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1)) *
        ENNReal.ofReal (bandMaj δL (A.2 - (Ψ z).2)) * G z * F z) := by
    intro z
    have hp0 := posMaj_nonneg L (A.1 - (Ψ z).1)
    have hf1 := fastMaj_le_one δL (A.2 - (Ψ z).2)
    have hf0 := fastMaj_nonneg δL (A.2 - (Ψ z).2)
    have hb0 := bandMaj_nonneg δL (A.2 - (Ψ z).2)
    have hle : posMaj L (A.1 - (Ψ z).1) * (c1 * fastMaj δL (A.2 - (Ψ z).2) +
        c2 * bandMaj δL (A.2 - (Ψ z).2)) ≤ c1 * posMaj L (A.1 - (Ψ z).1) +
        c2 * (posMaj L (A.1 - (Ψ z).1) * bandMaj δL (A.2 - (Ψ z).2)) := by
      have hpf : posMaj L (A.1 - (Ψ z).1) * fastMaj δL (A.2 - (Ψ z).2) ≤ posMaj L (A.1 - (Ψ z).1) :=
        mul_le_of_le_one_right hp0 hf1
      calc posMaj L (A.1 - (Ψ z).1) * (c1 * fastMaj δL (A.2 - (Ψ z).2) +
            c2 * bandMaj δL (A.2 - (Ψ z).2))
          = c1 * (posMaj L (A.1 - (Ψ z).1) * fastMaj δL (A.2 - (Ψ z).2)) +
            c2 * (posMaj L (A.1 - (Ψ z).1) * bandMaj δL (A.2 - (Ψ z).2)) := by ring
        _ ≤ _ := by gcongr
    have h1 : ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1) * (c1 * fastMaj δL (A.2 - (Ψ z).2) +
        c2 * bandMaj δL (A.2 - (Ψ z).2))) ≤
        ENNReal.ofReal c1 * ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1)) +
        ENNReal.ofReal c2 * (ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1)) *
          ENNReal.ofReal (bandMaj δL (A.2 - (Ψ z).2))) := by
      refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hc1,
        ENNReal.ofReal_mul hc2, ENNReal.ofReal_mul hp0]
    calc ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1) * (c1 * fastMaj δL (A.2 - (Ψ z).2) +
          c2 * bandMaj δL (A.2 - (Ψ z).2))) * G z * F z
        ≤ (ENNReal.ofReal c1 * ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1)) +
          ENNReal.ofReal c2 * (ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1)) *
            ENNReal.ofReal (bandMaj δL (A.2 - (Ψ z).2)))) * G z * F z :=
          mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = _ := by ring
  calc _ ≤ ∫⁻ z, (ENNReal.ofReal c1 * (ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1)) * G z * F z) +
        ENNReal.ofReal c2 * (ENNReal.ofReal (posMaj L (A.1 - (Ψ z).1)) *
          ENNReal.ofReal (bandMaj δL (A.2 - (Ψ z).2)) * G z * F z)) := lintegral_mono hpt
    _ = _ := by
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Combination of the two per-scale bounds into `C L^{d-2α+b} σ^{-b}`. -/
theorem scale_combine {L δL σ H α b Cp Cb : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (hδ : 0 < δL)
    (hδ1 : δL ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (hα : 0 < α)
    (hb : 0 ≤ b) (hbα : b ≤ α - 1) (hbd : b + 1 ≤ d) (hCp : 0 ≤ Cp) (hCb : 0 ≤ Cb)
    {IP IB : ℝ≥0∞} (hP : IP ≤ ENNReal.ofReal (Cp * L ^ d * (L + σ) ^ (-α)))
    (hB : IB ≤ ENNReal.ofReal (Cb * (L ^ d * δL ^ d + (L ^ d * L ^ (-α) * δL ^ d) ^ (1 - b / α) *
      (L ^ d * (δL ^ d * δL ^ (-α) * σ ^ (-α))) ^ (1 - (1 - b / α))))) :
    ENNReal.ofReal (σ * L ^ (-α - 1) + H * L ^ (-α)) * IP +
        ENNReal.ofReal (L ^ (-α) * δL⁻¹) * IB ≤
      ENNReal.ofReal (2 * (Cp + Cb) * (L ^ ((d : ℝ) - 2 * α + b) * σ ^ (-b))) := by
  have hpa := pos_alg (d := d) hL hσ hH0 hH1 hb hbα
  have hba := band_alg (d := d) hL hL1 hδ hδ1 hσ hσ1 hα hb (by linarith) hbd
  have hc1 : 0 ≤ σ * L ^ (-α - 1) + H * L ^ (-α) := by positivity
  have hc2 : 0 ≤ L ^ (-α) * δL⁻¹ := by positivity
  calc ENNReal.ofReal (σ * L ^ (-α - 1) + H * L ^ (-α)) * IP +
        ENNReal.ofReal (L ^ (-α) * δL⁻¹) * IB
      ≤ ENNReal.ofReal (σ * L ^ (-α - 1) + H * L ^ (-α)) *
          ENNReal.ofReal (Cp * L ^ d * (L + σ) ^ (-α)) +
        ENNReal.ofReal (L ^ (-α) * δL⁻¹) *
          ENNReal.ofReal (Cb * (L ^ d * δL ^ d + (L ^ d * L ^ (-α) * δL ^ d) ^ (1 - b / α) *
            (L ^ d * (δL ^ d * δL ^ (-α) * σ ^ (-α))) ^ (1 - (1 - b / α)))) := by gcongr
    _ = ENNReal.ofReal (Cp * ((σ * L ^ (-α - 1) + H * L ^ (-α)) * (L ^ d * (L + σ) ^ (-α))) +
          Cb * (L ^ (-α) * δL⁻¹ * (L ^ d * δL ^ d + (L ^ d * L ^ (-α) * δL ^ d) ^ (1 - b / α) *
            (L ^ d * (δL ^ d * δL ^ (-α) * σ ^ (-α))) ^ (1 - (1 - b / α))))) := by
        rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left hpa hCp
        have := mul_le_mul_of_nonneg_left hba hCb
        nlinarith

/-- Expansion of `g'` at `(A, Ψ z)` into its constant and its dyadic scales, under the integral. -/
theorem gPrime_lintegral_expand {Ψ : Phase d → Phase d} (hΨ : Continuous Ψ) {G F : Phase d → ℝ≥0∞}
    (hG : Measurable G) (hF : Measurable F) (A : Phase d) {N δ H α M r₀ σ : ℝ} (hN : 0 < N)
    (hH : 0 < H) (hσ : 0 ≤ σ) {n : ℕ} (hn : ∀ m : ℕ, n ≤ m → (2 : ℝ) ^ (-(m : ℝ)) < M) :
    ∫⁻ z, ENNReal.ofReal (gPrime N δ H α M r₀ σ A (Ψ z)) * G z * F z ≤
      ENNReal.ofReal H * (∫⁻ z, G z * F z) + ∑ m ∈ (Finset.range n).filter
        (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀),
        ∫⁻ z, ENNReal.ofReal (posMaj ((2 : ℝ) ^ (-(m : ℝ))) (A.1 - (Ψ z).1) *
          ((σ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) + H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α)) *
              fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (A.2 - (Ψ z).2) +
            ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
              bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (A.2 - (Ψ z).2))) * G z * F z := by
  set S := (Finset.range n).filter
    (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hS
  set Tm : ℕ → Phase d → ℝ := fun m z => posMaj ((2 : ℝ) ^ (-(m : ℝ))) (A.1 - (Ψ z).1) *
    ((σ * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α - 1) + H * ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α)) *
        fastMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (A.2 - (Ψ z).2) +
      ((2 : ℝ) ^ (-(m : ℝ))) ^ (-α) * (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))))⁻¹ *
        bandMaj (deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ)))) (A.2 - (Ψ z).2)) with hTm
  have hT0 : ∀ m z, 0 ≤ Tm m z := fun m z =>
    gPrime_term_nonneg hN hH.le hσ (by positivity) _ _ (by unfold deltaL; positivity)
  have hTc : ∀ m, Continuous (Tm m) := by
    intro m
    have h1 : Continuous fun z => A.1 - (Ψ z).1 := continuous_const.sub (continuous_fst.comp hΨ)
    have h2 : Continuous fun z => A.2 - (Ψ z).2 := continuous_const.sub (continuous_snd.comp hΨ)
    exact ((contDiff_posMaj (n := 0)).continuous.comp h1).mul
      ((continuous_const.mul ((contDiff_fastMaj (n := 0)).continuous.comp h2)).add
        (continuous_const.mul ((contDiff_bandMaj (n := 0)).continuous.comp h2)))
  have hpt : ∀ z, ENNReal.ofReal (gPrime N δ H α M r₀ σ A (Ψ z)) * G z * F z ≤
      ENNReal.ofReal H * (G z * F z) + ∑ m ∈ S, ENNReal.ofReal (Tm m z) * G z * F z := by
    intro z
    rw [gPrime_eq_sum N δ H α r₀ σ hn A (Ψ z)]
    calc ENNReal.ofReal (H + ∑ m ∈ S, Tm m z) * G z * F z
        ≤ (ENNReal.ofReal H + ∑ m ∈ S, ENNReal.ofReal (Tm m z)) * G z * F z := by
          gcongr
          exact (ENNReal.ofReal_add_le).trans_eq (by
            rw [ENNReal.ofReal_sum_of_nonneg fun m _ => hT0 m z])
      _ = _ := by rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]; ring
  calc ∫⁻ z, ENNReal.ofReal (gPrime N δ H α M r₀ σ A (Ψ z)) * G z * F z
      ≤ ∫⁻ z, (ENNReal.ofReal H * (G z * F z) + ∑ m ∈ S, ENNReal.ofReal (Tm m z) * G z * F z) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal H * (∫⁻ z, G z * F z) +
          ∑ m ∈ S, ∫⁻ z, ENNReal.ofReal (Tm m z) * G z * F z := by
        have hGF : Measurable fun z => G z * F z := hG.mul hF
        have hHGF : Measurable fun z => ENNReal.ofReal H * (G z * F z) := hGF.const_mul _
        have hTm : ∀ m ∈ S, Measurable fun z => ENNReal.ofReal (Tm m z) * G z * F z := fun m _ =>
          ((ENNReal.measurable_ofReal.comp (hTc m).measurable).mul hG).mul hF
        rw [lintegral_add_left hHGF, lintegral_const_mul _ hGF, lintegral_finset_sum _ hTm]

end KineticRiesz.Impl.LaneC.LemFieldderAux
