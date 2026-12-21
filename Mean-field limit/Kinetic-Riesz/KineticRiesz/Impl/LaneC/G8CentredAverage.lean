module

public import KineticRiesz.Impl.LaneC.G8HilbertFL1
public import KineticRiesz.Impl.LaneC.PropGradientHilbertApp
public import KineticRiesz.Impl.LaneC.LemFieldderRowFacts

/-!
# prop:gradient G8 leaf G8f (author E): the centred average of the displayed field against a weight (l.2722-2733)

`g8_centred_average_sq` (statement: `Workers/M/notes/G8_SPLIT.txt`, sha 4cdfe1cd): for a deterministic weight `a`,
`|a| ≤ Ca ω_t²`, `E |∫ ⟨a, A_I⟩|² ≤ (C Ca)²/N`. Route: `∫ ⟨a(z), Σ_k F(z, Z_k)⟩ dz = Σ_k Y(Z_k)` with
`Y(y) = ∫ ⟨a(z), F(z,y)⟩ dz`, centred under `f_t` (Fubini + `winF_centered`), `|Y| ≤ Ca C` (`g8_hilbert_F_L1`, second clause),
orthogonality `sum_centered_sq`, and `(N-1)^{-2} N ≤ 4/N`. `H ≤ τ₀`, `H ≤ 1` from `H ≤ N^{-κ}` for large `N`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux
open Filter Topology
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- `(N-1)^{-2} c ≤ 4/N` for `2 ≤ N`, `c ≤ N`. -/
theorem g8_inv_sub_sq_mul_le {N c : ℝ} (hN : 2 ≤ N) (hc : c ≤ N) :
    ((N - 1)⁻¹) ^ 2 * c ≤ 4 / N := by
  have hN1 : 0 < N - 1 := by linarith
  have hN0 : 0 < N := by linarith
  rw [inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (pow_pos hN1 2) hN0]
  nlinarith

/-- **G8f.** The centred average of the displayed field against a weight. -/
theorem g8_centred_average_sq (hd : 2 ≤ d) (hs : 0 ≤ s) (hKreg : ContDiffOn ℝ 2 K {0}ᶜ)
    (hK : KernelBounds s CK K) (hrange : EqRange d s) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hf : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {r₀ : ℝ} (hr₀ : 0 < r₀) {e : ℝ}
    (hαs : 1 + s ≤ alpha d e) (he : 0 < e) (he2 : e < 1 / 2) (κ K₀ : ℝ) (hκ : 0 < κ) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ H M : ℝ,
      ShiftRegime d e κ K₀ r₀ δ N H M → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ (I : Finset (Fin N)) (ξ : ℝ → ℝ), Measurable ξ → (∀ u, |ξ u| ≤ 1) →
      ∀ (Ca : ℝ) (a : Phase d → Pos d), Measurable a → (∀ z, ‖a z‖ ≤ Ca * shearWeight w t z) →
      ∫⁻ Z, ‖∫ z, inner ℝ (a z) (((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, H⁻¹ • ∫ u in (max (t - H) 0)..t,
          ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u) (flowAt Zf u t z) (flowAt Zf u t (Z k)))‖ₑ ^ 2
        ∂(densAtN f t N) ≤ ENNReal.ofReal ((C * Ca) ^ 2 / N) := by
  obtain ⟨CF, hCF, τ₀, hτ₀, hF⟩ := g8_hilbert_F_L1 hd hs hKreg hK hrange hw hf hZ hχ hr₀ hαs he he2
  intro δ hδ0 hδ1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_rpow_neg_le hκ (lt_min hτ₀ one_pos))
  refine ⟨2 * CF, by positivity, N₀, fun N hN H M hreg t ht I ξ hξm hξ Ca a ham ha => ?_⟩
  obtain ⟨hN2, -, -, -, -, hNM, hMH, hHκ, -⟩ := id hreg
  have hN0 : (0 : ℝ) < N := by linarith
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hNM
  have hH : 0 < H := hM.trans_le hMH
  have hHm : H ≤ min τ₀ 1 := hHκ.trans (hN₀ N hN)
  have hHτ : H ≤ τ₀ := hHm.trans (min_le_left _ _)
  have hH1 : H ≤ 1 := hHm.trans (min_le_right _ _)
  have h0 : 0 ≤ max (t - H) 0 := le_max_right _ _
  have hat : max (t - H) 0 ≤ t := max_le (by linarith) ht.1
  have htH : t - max (t - H) 0 ≤ H := by have := le_max_left (t - H) 0; linarith
  have : IsProbabilityMeasure (densAt f t) := isProbabilityMeasure_densAt hf₀ hf ht
  obtain ⟨B, hB0, hB⟩ := Ksharp_bdd_lip hd hs hKreg hK hχ hr₀ hM (N : ℝ) δ H (alpha d e)
  have hB' : ∀ p q : Phase d, ‖Ksharp K χ r₀ M N δ H (alpha d e) p q‖ ≤ B := fun p q =>
    (hB (p, q) (p, q)).1
  set F : Phase d → Phase d → Pos d := fun z y => H⁻¹ • ∫ u in (max (t - H) 0)..t,
    ξ u • Lsharp K χ r₀ M N δ H (alpha d e) (f u) (flowAt Zf u t z) (flowAt Zf u t y) with hFdef
  have hFb : ∀ z y, ‖F z y‖ ≤ 2 * B := fun z y => winF_norm_le hf₀ hf hB' hξ hH h0 hat ht.2 htH z y
  have hFm : StronglyMeasurable (Function.uncurry F) :=
    winF_sm hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H _ hξm h0 hat ht.2
  have hF0 : ∀ z, ∫ y, F z y ∂(densAt f t) = 0 := fun z =>
    winF_centered hd hs hKreg hK hrange hw hf₀ hf hZ hχ hr₀ hM N δ H _ hξm hξ h0 hat ht.2 z
  -- the weight
  have hωm : Measurable (shearWeight w t) := by
    unfold shearWeight
    exact (hw.2.1.continuous.comp
      ((continuous_fst.sub (continuous_snd.const_smul t)).prodMk continuous_snd)).measurable
  have hω0 : ∀ z, 0 ≤ shearWeight w t z := fun z => (hw.1 _).le
  have hωi : Integrable (shearWeight w t) := by
    have hwint : Integrable w := hw.2.2.2.mono' hw.2.1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (hw.1 z)]
        nlinarith [hw.1 z, sq_nonneg ‖z.2‖])
    refine ⟨hωm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hω0), lintegral_shearWeight_eq hw t,
      ← ofReal_integral_eq_lintegral_ofReal hwint (Filter.Eventually.of_forall fun z => (hw.1 z).le)]
    exact ENNReal.ofReal_lt_top
  have hCa : 0 ≤ Ca := by
    have h1 := (norm_nonneg _).trans (ha 0)
    have h2 : 0 < shearWeight w t 0 := hw.1 _
    by_contra hc
    have : Ca * shearWeight w t 0 < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hc) h2
    linarith
  -- the joint integrand `⟨a(z), F(z,y)⟩`
  set G : Phase d → Phase d → ℝ := fun z y => ⟪a z, F z y⟫_ℝ with hGdef
  have hGm : StronglyMeasurable (Function.uncurry G) :=
    (ham.comp measurable_fst).stronglyMeasurable.inner hFm
  have hGb : ∀ z y, |G z y| ≤ Ca * shearWeight w t z * (2 * B) := fun z y =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (ha z) (hFb z y) (norm_nonneg _)
      (mul_nonneg hCa (hω0 z)))
  have hGi : ∀ y, Integrable (fun z => G z y) := fun y =>
    (hωi.const_mul (Ca)).mul_const (2 * B) |>.mono' (sm_fst_slice hGm y).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hGb z y)
  set Y : Phase d → ℝ := fun y => ∫ z, G z y with hYdef
  have hYm : StronglyMeasurable Y := hGm.integral_prod_left
  -- `|Y| ≤ Ca CF`
  have hYb : ∀ y, ‖Y y‖ ≤ Ca * CF := fun y => by
    have hI : ∫ z, shearWeight w t z * ‖F z y‖ ≤ CF := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun z => mul_nonneg (hω0 z) (norm_nonneg _))
        (hωm.aestronglyMeasurable.mul (sm_fst_slice hFm y).norm.aestronglyMeasurable)]
      refine ENNReal.toReal_le_of_le_ofReal hCF.le
        (le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hF κ K₀ δ N H M hreg hHτ hH1 t ht ξ hξ y).2)
      rw [ENNReal.ofReal_mul (hω0 z), ofReal_norm]
    have hi2 : Integrable fun z => shearWeight w t z * ‖F z y‖ :=
      (hωi.mul_const (2 * B)).mono' (hωm.aestronglyMeasurable.mul (sm_fst_slice hFm y).norm.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hω0 z) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hFb z y) (hω0 z))
    calc ‖Y y‖ ≤ ∫ z, ‖G z y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, Ca * (shearWeight w t z * ‖F z y‖) := by
          refine integral_mono (hGi y).norm (hi2.const_mul Ca) fun z => ?_
          rw [Real.norm_eq_abs, ← mul_assoc]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _))
      _ = Ca * ∫ z, shearWeight w t z * ‖F z y‖ := integral_const_mul _ _
      _ ≤ Ca * CF := mul_le_mul_of_nonneg_left hI hCa
  -- centring
  have hY0 : ∫ y, Y y ∂(densAt f t) = 0 := by
    have hint : Integrable (Function.uncurry G) ((volume : Measure (Phase d)).prod (densAt f t)) := by
      refine (((hωi.const_mul Ca).mul_const (2 * B)).mul_prod (integrable_const (1 : ℝ))).mono'
        hGm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, mul_one]
      exact hGb p.1 p.2
    rw [hYdef]
    simp only
    rw [← integral_integral_swap hint]
    have hz : ∀ z, ∫ y, G z y ∂(densAt f t) = 0 := fun z => by
      have hFi : Integrable (fun y => F z y) (densAt f t) :=
        Integrable.of_bound (sm_snd_slice hFm z).aestronglyMeasurable (2 * B)
          (Filter.Eventually.of_forall fun y => hFb z y)
      simp only [hGdef]
      rw [integral_inner hFi, hF0 z, inner_zero_right]
    simp only [hz, integral_zero]
  -- the average as a sum of `Y`
  have hsumY : ∀ Z : Config d N, ∫ z, ⟪a z, ((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, F z (Z k)⟫_ℝ =
      ((N : ℝ) - 1)⁻¹ * ∑ k ∈ I, Y (Z k) := fun Z => by
    simp only [inner_smul_right, inner_sum]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => hGi (Z k)]
  change ∫⁻ Z, ‖∫ z, ⟪a z, ((N : ℝ) - 1)⁻¹ • ∑ k ∈ I, F z (Z k)⟫_ℝ‖ₑ ^ 2 ∂(densAtN f t N) ≤ _
  simp only [hsumY]
  unfold densAtN
  have hYk : ∀ k : Fin N, StronglyMeasurable fun Z : Config d N => Y (Z k) := fun k =>
    hYm.comp_measurable (measurable_pi_apply k)
  have hSm : StronglyMeasurable fun Z : Config d N => ‖((N : ℝ) - 1)⁻¹ * ∑ k ∈ I, Y (Z k)‖ ^ 2 :=
    ((Finset.stronglyMeasurable_fun_sum I fun k _ => hYk k).const_mul _).norm.pow 2
  have hint : Integrable (fun Z : Config d N => ‖((N : ℝ) - 1)⁻¹ * ∑ k ∈ I, Y (Z k)‖ ^ 2)
      (Measure.pi fun _ : Fin N => densAt f t) := by
    refine Integrable.of_bound hSm.aestronglyMeasurable
      ((‖((N : ℝ) - 1)⁻¹‖ * ((I.card : ℝ) * (Ca * CF))) ^ 2) (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hYb (Z k)).trans (le_of_eq (nsmul_eq_mul _ _))))
      (norm_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    |>.trans (lintegral_congr fun Z => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc0 : 0 ≤ ((N : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have e1 : ∫ Z, ‖((N : ℝ) - 1)⁻¹ * ∑ k ∈ I, Y (Z k)‖ ^ 2 ∂(Measure.pi fun _ : Fin N => densAt f t) =
      (((N : ℝ) - 1)⁻¹) ^ 2 * ((I.card : ℝ) * ∫ y, ‖Y y‖ ^ 2 ∂(densAt f t)) := by
    simp_rw [norm_mul, mul_pow, Real.norm_of_nonneg hc0]
    rw [integral_const_mul, sum_centered_sq (densAt f t) hYm hYb hY0 I]
  rw [e1]
  have hY2 : ∫ y, ‖Y y‖ ^ 2 ∂(densAt f t) ≤ (Ca * CF) ^ 2 := by
    calc ∫ y, ‖Y y‖ ^ 2 ∂(densAt f t) ≤ ∫ _y, (Ca * CF) ^ 2 ∂(densAt f t) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
            (Filter.Eventually.of_forall fun y => pow_le_pow_left₀ (norm_nonneg _) (hYb y) 2)
      _ = (Ca * CF) ^ 2 := by simp
  have hcard : (I.card : ℝ) ≤ N := by
    have := Finset.card_le_univ I
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hY20 : 0 ≤ ∫ y, ‖Y y‖ ^ 2 ∂(densAt f t) := integral_nonneg fun _ => sq_nonneg _
  calc ((N : ℝ) - 1)⁻¹ ^ 2 * ((I.card : ℝ) * ∫ y, ‖Y y‖ ^ 2 ∂(densAt f t))
      = (((N : ℝ) - 1)⁻¹ ^ 2 * I.card) * ∫ y, ‖Y y‖ ^ 2 ∂(densAt f t) := by ring
    _ ≤ (4 / N) * (Ca * CF) ^ 2 :=
        mul_le_mul (g8_inv_sub_sq_mul_le hN2 hcard) hY2 hY20 (by positivity)
    _ = (2 * CF * Ca) ^ 2 / N := by ring

end KineticRiesz.Impl.LaneC.PropGradientAux
