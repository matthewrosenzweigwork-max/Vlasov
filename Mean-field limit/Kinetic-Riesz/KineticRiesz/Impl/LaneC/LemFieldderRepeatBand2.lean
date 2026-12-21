module

public import KineticRiesz.Impl.LaneC.LemFieldderRepeatBand
public import KineticRiesz.Impl.LaneC.LemFieldderRepeatSum

/-!
# lem:fieldder, node eq:repeat: the velocity cutoff term, assembly (l.2236-2250)

`band_core`: the box integral `∫ 1{y ∈ B̄(c₁,3L)} 1{p ∈ B̄(c₂,3δ)} (1 + |y' - X(y,p)|^{-α})` is at most
`K (L^d δ^d + B₁^θ B₂^{1-θ})` with the two fiber bounds `B₁ = L^d L^{-α} δ^d` and
`B₂ = L^d δ^d δ^{-α} σ^{-α}` (source: "the smaller of `C L^ρ δ_L^d` and `C L^d σ^{-α} δ_L^ρ`").
`repeat_band_scale`: the same for the flow, after the antilipschitz change to the time-`w`
coordinates `z(w) = Z_{w,t}(z)`.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

theorem band_core {α : ℝ} (hα0 : 0 ≤ α) (hαd : α < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X : Phase d → Pos d} {σ ℓ : ℝ}, Continuous X → 0 < σ → ℓ ≤ 1 / 4 →
      ℓ ≤ σ / 4 →
      (∀ z z' : Phase d, ‖(X z - z.1 - σ • z.2) - (X z' - z'.1 - σ • z'.2)‖ ≤ ℓ * ‖z - z'‖) →
      ∀ (c₁ c₂ y' : Pos d) (L δL θ : ℝ), 0 < L → 0 < δL → 0 ≤ θ → θ ≤ 1 →
      ∫⁻ q : Phase d, (closedBall c₁ (3 * L)).indicator 1 q.1 *
          (closedBall c₂ (3 * δL)).indicator 1 q.2 * ENNReal.ofReal (1 + ‖y' - X q‖ ^ (-α)) ≤
        ENNReal.ofReal (K * (L ^ d * δL ^ d + (L ^ d * L ^ (-α) * δL ^ d) ^ θ *
          (L ^ d * (δL ^ d * δL ^ (-α) * σ ^ (-α))) ^ (1 - θ))) := by
  obtain ⟨K1, hK10, hB1⟩ := band_B1 (d := d) hα0 hαd
  obtain ⟨K2, hK20, hB2⟩ := band_B2 (d := d) hα0 hαd
  set vB := (volume (closedBall (0 : Pos d) 1)).toReal with hvB
  have hvB0 : 0 ≤ vB := ENNReal.toReal_nonneg
  refine ⟨9 ^ d * vB ^ 2 + (K1 + K2), by positivity,
    fun {X σ ℓ} hXc hσ hℓ1 hℓ2 hR c₁ c₂ y' L δL θ hL hδ hθ0 hθ1 => ?_⟩
  set i1 : Phase d → ℝ≥0∞ := fun q => (closedBall c₁ (3 * L)).indicator 1 q.1 with hi1
  set i2 : Phase d → ℝ≥0∞ := fun q => (closedBall c₂ (3 * δL)).indicator 1 q.2 with hi2
  set Q := ∫⁻ q : Phase d, i1 q * i2 q * ENNReal.ofReal (‖y' - X q‖ ^ (-α)) with hQ
  have hQ1 : Q ≤ ENNReal.ofReal ((K1 + K2) * (L ^ d * L ^ (-α) * δL ^ d)) :=
    (hB1 hXc hℓ1 hR c₁ c₂ y' L δL hL hδ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have hQ2 : Q ≤ ENNReal.ofReal ((K1 + K2) * (L ^ d * (δL ^ d * δL ^ (-α) * σ ^ (-α)))) :=
    (hB2 hXc hσ hℓ2 hR c₁ c₂ y' L δL hL hδ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  set b1 := L ^ d * L ^ (-α) * δL ^ d with hb1
  set b2 := L ^ d * (δL ^ d * δL ^ (-α) * σ ^ (-α)) with hb2
  have hb10 : 0 ≤ b1 := by positivity
  have hb20 : 0 ≤ b2 := by positivity
  have hQt : Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ1
  have hQint : Q ≤ ENNReal.ofReal ((K1 + K2) * (b1 ^ θ * b2 ^ (1 - θ))) := by
    rw [← ENNReal.ofReal_toReal hQt]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (ENNReal.toReal_le_toReal hQt ENNReal.ofReal_ne_top).2 hQ1
    have h2 := (ENNReal.toReal_le_toReal hQt ENNReal.ofReal_ne_top).2 hQ2
    rw [ENNReal.toReal_ofReal (by positivity)] at h1 h2
    refine (le_rpow_interp ENNReal.toReal_nonneg hθ0 hθ1 h1 h2).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hb10, Real.mul_rpow (by positivity) hb20]
    have hk : (K1 + K2) ^ θ * (K1 + K2) ^ (1 - θ) = K1 + K2 := by
      rw [← Real.rpow_add' (by positivity) (by norm_num : θ + (1 - θ) ≠ 0)]; simp
    calc (K1 + K2) ^ θ * b1 ^ θ * ((K1 + K2) ^ (1 - θ) * b2 ^ (1 - θ))
        = ((K1 + K2) ^ θ * (K1 + K2) ^ (1 - θ)) * (b1 ^ θ * b2 ^ (1 - θ)) := by ring
      _ = _ := by rw [hk]
  have hP : ∫⁻ q : Phase d, i1 q * i2 q = ENNReal.ofReal (9 ^ d * vB ^ 2 * (L ^ d * δL ^ d)) := by
    rw [hi1, hi2, Measure.volume_eq_prod,
      lintegral_prod_mul (measurable_one.indicator measurableSet_closedBall).aemeasurable
        (measurable_one.indicator measurableSet_closedBall).aemeasurable,
      lintegral_indicator_one measurableSet_closedBall, lintegral_indicator_one measurableSet_closedBall,
      vol_closedBall_pos c₁ (by positivity : (0 : ℝ) ≤ 3 * L),
      vol_closedBall_pos c₂ (by positivity : (0 : ℝ) ≤ 3 * δL),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, mul_pow, show (9 : ℝ) ^ d = 3 ^ d * 3 ^ d by rw [← mul_pow]; norm_num]
    ring
  have hsplit : ∀ q : Phase d, i1 q * i2 q * ENNReal.ofReal (1 + ‖y' - X q‖ ^ (-α)) =
      i1 q * i2 q + i1 q * i2 q * ENNReal.ofReal (‖y' - X q‖ ^ (-α)) := fun q => by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, mul_add, mul_one]
  have hm12 : Measurable fun q : Phase d => i1 q * i2 q :=
    (measurable_ind_fst c₁ (3 * L)).mul (measurable_ind_snd c₂ (3 * δL))
  calc ∫⁻ q : Phase d, i1 q * i2 q * ENNReal.ofReal (1 + ‖y' - X q‖ ^ (-α))
      = (∫⁻ q : Phase d, i1 q * i2 q) + Q := by
        simp_rw [hsplit]; rw [lintegral_add_left hm12]
    _ ≤ ENNReal.ofReal (9 ^ d * vB ^ 2 * (L ^ d * δL ^ d)) +
          ENNReal.ofReal ((K1 + K2) * (b1 ^ θ * b2 ^ (1 - θ))) := by rw [hP]; gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hA : 0 ≤ L ^ d * δL ^ d := by positivity
        have hB : 0 ≤ b1 ^ θ * b2 ^ (1 - θ) := by positivity
        have : 0 ≤ 9 ^ d * vB ^ 2 := by positivity
        nlinarith [mul_nonneg this hB, mul_nonneg (by positivity : (0 : ℝ) ≤ K1 + K2) hA]

/-- eq:repeat, velocity cutoff on scale `L` at lag `σ = t - u ∈ (0, τ₁]`, any `θ ∈ [0,1]`. -/
theorem repeat_band_scale (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {α : ℝ} (hα0 : 0 ≤ α)
    (hαd : α < d) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, u < t →
      t - u ≤ τ₁ → ∀ (a : Phase d) (L δL θ : ℝ), 0 < L → 0 < δL → 0 ≤ θ → θ ≤ 1 →
      ∫⁻ z, ENNReal.ofReal (posMaj L ((flowAt Z u t a).1 - (flowAt Z u t z).1)) *
          ENNReal.ofReal (bandMaj δL ((flowAt Z u t a).2 - (flowAt Z u t z).2)) *
          ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z) ≤
        ENNReal.ofReal (C * (L ^ d * δL ^ d + (L ^ d * L ^ (-α) * δL ^ d) ^ θ *
          (L ^ d * (δL ^ d * δL ^ (-α) * (t - u) ^ (-α))) ^ (1 - θ))) := by
  obtain ⟨hinv, ⟨Lf, hLf⟩, -⟩ := flowAt_inv_lip_drift hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨-, hc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Cr, hCr0, hRl⟩ := row_lip hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨C', hC'0, hC'⟩ := f_le_shear hw hsol
  obtain ⟨Bw, hBw0, hBw⟩ := KineticRiesz.Impl.LaneB.Vacuum.weight_bounded hw
  obtain ⟨A, hA⟩ := KineticRiesz.Impl.LaneC.PairFlow.lintegral_comp_le_of_antilipschitz d
  obtain ⟨Kc, hKc0, hcore⟩ := band_core (d := d) hα0 hαd
  refine ⟨1 / (4 * (Cr + 1)), by positivity, C' * Bw * ((A * Lf : ℝ≥0) : ℝ) ^ (d + d) * Kc,
    by positivity, fun u hu t ht hut hτ a L δL θ hL hδ hθ0 hθ1 => ?_⟩
  set σ := t - u with hσdef
  have hσ : 0 < σ := by linarith
  have hσ1 : σ ≤ 1 := hτ.trans (by
    rw [div_le_one (by positivity)]; linarith)
  have hCσ : Cr * σ ≤ 1 / 4 := by
    have h4 : Cr * σ ≤ Cr * (1 / (4 * (Cr + 1))) := mul_le_mul_of_nonneg_left hτ hCr0
    have h5 : Cr * (1 / (4 * (Cr + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hℓ1 : Cr * σ ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg hCr0 hσ.le]
  have hℓ2 : Cr * σ ^ 2 ≤ σ / 4 := by nlinarith
  set Ψ := flowAt Z u t with hΨ
  set X : Phase d → Pos d := fun q => (flowAt Z t u q).1 with hX
  have hXc : Continuous X := continuous_fst.comp
    (hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
      Continuous fun q : Phase d => (t, u, q)))
  have hΨc : Continuous Ψ := hc.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id) :
      Continuous fun q : Phase d => (u, t, q))
  have hR : ∀ z z' : Phase d, ‖(X z - z.1 - σ • z.2) - (X z' - z'.1 - σ • z'.2)‖ ≤
      Cr * σ ^ 2 * ‖z - z'‖ := fun z z' => hRl t ht u hu z z'
  have hanti : AntilipschitzWith Lf Ψ := (hLf t u).to_rightInverse fun z => hinv u hu t ht z
  set G : Phase d → ℝ≥0∞ := fun q => (closedBall (Ψ a).1 (3 * L)).indicator 1 q.1 *
    (closedBall (Ψ a).2 (3 * δL)).indicator 1 q.2 * ENNReal.ofReal (1 + ‖a.1 - X q‖ ^ (-α))
    with hG
  have hGm : Measurable G := ((measurable_ind_fst _ _).mul (measurable_ind_snd _ _)).mul
    (ENNReal.measurable_ofReal.comp (measurable_const.add
      ((measurable_const.sub hXc.measurable).norm.pow_const _)))
  have hpt : ∀ z, ENNReal.ofReal (posMaj L ((Ψ a).1 - (Ψ z).1)) *
      ENNReal.ofReal (bandMaj δL ((Ψ a).2 - (Ψ z).2)) *
      ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z) ≤
      ENNReal.ofReal (C' * Bw) * G (Ψ z) := by
    intro z
    have hz : X (Ψ z) = z.1 := by simp only [hX, hΨ]; rw [hinv u hu t ht z]
    have hp1 : ENNReal.ofReal (posMaj L ((Ψ a).1 - (Ψ z).1)) ≤
        (closedBall (Ψ a).1 (3 * L)).indicator 1 (Ψ z).1 := by
      have := posMaj_le_indicator hL (Ψ a).1 (Ψ z).1
      rwa [show 2 * (3 * L / 2) = 3 * L by ring] at this
    have hp2 : ENNReal.ofReal (bandMaj δL ((Ψ a).2 - (Ψ z).2)) ≤
        (closedBall (Ψ a).2 (3 * δL)).indicator 1 (Ψ z).2 := by
      by_cases hq : (Ψ z).2 ∈ closedBall (Ψ a).2 (3 * δL)
      · rw [indicator_of_mem hq, Pi.one_apply, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (bandMaj_le_one _ _)
      · rw [indicator_of_notMem hq, bandMaj_eq_zero_of_ge hδ, ENNReal.ofReal_zero]
        simp only [mem_closedBall, dist_eq_norm, not_le] at hq
        rw [norm_sub_rev]; linarith
    have hf : ENNReal.ofReal (f t z) ≤ ENNReal.ofReal (C' * Bw) := by
      refine (hC' t ht z).trans ?_
      rw [← ENNReal.ofReal_mul hC'0]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hBw _) hC'0)
    calc ENNReal.ofReal (posMaj L ((Ψ a).1 - (Ψ z).1)) *
          ENNReal.ofReal (bandMaj δL ((Ψ a).2 - (Ψ z).2)) *
          ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z)
        ≤ (closedBall (Ψ a).1 (3 * L)).indicator 1 (Ψ z).1 *
          (closedBall (Ψ a).2 (3 * δL)).indicator 1 (Ψ z).2 *
          ENNReal.ofReal (1 + ‖a.1 - X (Ψ z)‖ ^ (-α)) * ENNReal.ofReal (C' * Bw) := by
          rw [hz]; gcongr
      _ = _ := by rw [hG]; ring
  calc ∫⁻ z, ENNReal.ofReal (posMaj L ((Ψ a).1 - (Ψ z).1)) *
          ENNReal.ofReal (bandMaj δL ((Ψ a).2 - (Ψ z).2)) *
          ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z)
      ≤ ∫⁻ z, ENNReal.ofReal (C' * Bw) * G (Ψ z) := lintegral_mono hpt
    _ = ENNReal.ofReal (C' * Bw) * ∫⁻ z, G (Ψ z) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C' * Bw) * (((A * Lf : ℝ≥0) : ℝ≥0∞) ^ (d + d) * ∫⁻ q, G q) :=
        mul_le_mul' le_rfl (hA hanti hΨc.measurable hGm)
    _ ≤ ENNReal.ofReal (C' * Bw) * (((A * Lf : ℝ≥0) : ℝ≥0∞) ^ (d + d) *
          ENNReal.ofReal (Kc * (L ^ d * δL ^ d + (L ^ d * L ^ (-α) * δL ^ d) ^ θ *
            (L ^ d * (δL ^ d * δL ^ (-α) * σ ^ (-α))) ^ (1 - θ)))) := by
        gcongr
        exact hcore hXc hσ hℓ1 hℓ2 hR (Ψ a).1 (Ψ a).2 a.1 L δL θ hL hδ hθ0 hθ1
    _ = _ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end KineticRiesz.Impl.LaneC.LemFieldderAux
