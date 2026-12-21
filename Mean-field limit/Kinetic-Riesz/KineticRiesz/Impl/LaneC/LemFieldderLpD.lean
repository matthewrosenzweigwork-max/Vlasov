module

public import KineticRiesz.Impl.LaneC.LemFieldderLpJ

/-!
# lem:fieldder, node eq:fieldlp (l.2287-2304)

`‖∂_{v_i} P_{ik}‖_{L^{p₀}_k} + ‖∂_{v_k} P_{ik}‖_{L^{p₀}_k} ≤ C H²`, uniformly in `z_i`, for both
summands `P_{ik} = PikU` (second range) and `PikE` (third range), with the weight `ω_t²` in `k`
("the same estimate holds using `ω²` in `k`", l.2289) — `fieldder_fieldlp` — and with `f_t`
(`lintegral_f_le_of_shear`, from `f_t ≤ C ω_t²`).

Proof: the majorant `|∂P| ≤ C J' + C H²` (`fieldder_majorant`, l.2198-2212), Minkowski, and the
`J'` bound `fieldlp_Jprime`.

Helper-level hypotheses (discharged by the provider): `1 ≤ p`, `(α+1) p < d` (`p₀ < d/(α+1)`,
l.2286) and `N^{-1+δ} H^{-α} ≤ 1` (l.2302-2303).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

/-- `L^p` bound from a pointwise majorant `g ≤ c₁ J + c₀` and `‖J‖_p ≤ B`. -/
theorem lp_of_majorant {α : Type*} [MeasurableSpace α] {μ : Measure α} {g J : α → ℝ}
    {c₁ c₀ B V p : ℝ} (hp : 1 ≤ p) (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hJm : AEMeasurable (fun a => ENNReal.ofReal (J a)) μ) (hJ0 : ∀ a, 0 ≤ J a)
    (hpt : ∀ a, g a ≤ c₁ * J a + c₀)
    (hJ : ∫⁻ a, ENNReal.ofReal (J a) ^ p ∂μ ≤ ENNReal.ofReal B ^ p)
    (hmass : μ Set.univ ≤ ENNReal.ofReal V) :
    ∫⁻ a, ENNReal.ofReal (g a) ^ p ∂μ ≤ ENNReal.ofReal (c₁ * B + c₀ * V ^ (1 / p)) ^ p := by
  have hp0 : 0 < p := by linarith
  apply lintegral_le_of_rpow_le hp0
  set F : α → ℝ≥0∞ := fun a => ENNReal.ofReal c₁ * ENNReal.ofReal (J a) with hFdef
  have hFm : AEMeasurable F μ := hJm.const_mul _
  have h1 : (∫⁻ a, ENNReal.ofReal (g a) ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ a, ((F + fun _ => ENNReal.ofReal c₀ : α → ℝ≥0∞) a) ^ p ∂μ) ^ (1 / p) := by
    refine ENNReal.rpow_le_rpow (lintegral_mono fun a => ENNReal.rpow_le_rpow ?_ hp0.le)
      (by positivity)
    calc ENNReal.ofReal (g a) ≤ ENNReal.ofReal (c₁ * J a + c₀) := ENNReal.ofReal_le_ofReal (hpt a)
      _ = ((F + fun _ => ENNReal.ofReal c₀ : α → ℝ≥0∞) a) := by
          rw [ENNReal.ofReal_add (mul_nonneg hc₁ (hJ0 a)) hc₀, ENNReal.ofReal_mul hc₁]; rfl
  have h2 := ENNReal.lintegral_Lp_add_le (μ := μ) (g := fun _ => ENNReal.ofReal c₀) hFm
    aemeasurable_const hp
  have hF : (∫⁻ a, F a ^ p ∂μ) ^ (1 / p) ≤ ENNReal.ofReal (c₁ * B) := by
    have e : ∫⁻ a, F a ^ p ∂μ = ENNReal.ofReal c₁ ^ p * ∫⁻ a, ENNReal.ofReal (J a) ^ p ∂μ := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
      exact lintegral_congr fun a => ENNReal.mul_rpow_of_nonneg _ _ hp0.le
    rw [e]
    calc (ENNReal.ofReal c₁ ^ p * ∫⁻ a, ENNReal.ofReal (J a) ^ p ∂μ) ^ (1 / p)
        ≤ (ENNReal.ofReal c₁ ^ p * ENNReal.ofReal B ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hJ) (by positivity)
      _ = ENNReal.ofReal (c₁ * B) := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ENNReal.ofReal_mul hc₁]
  have hG : (∫⁻ _a, ENNReal.ofReal c₀ ^ p ∂μ) ^ (1 / p) ≤ ENNReal.ofReal (c₀ * V ^ (1 / p)) := by
    have hint : ∫⁻ a, ENNReal.ofReal ((fun _ : α => (1 : ℝ)) a) ∂μ ≤ ENNReal.ofReal V := by
      simpa using hmass
    simpa only [mul_one] using lintegral_ofReal_mul_rpow_le (μ := μ)
      (F := fun _ : α => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => le_rfl) hc₀ hV hp hint
  calc (∫⁻ a, ENNReal.ofReal (g a) ^ p ∂μ) ^ (1 / p)
      ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ ENNReal.ofReal (c₁ * B) + ENNReal.ofReal (c₀ * V ^ (1 / p)) := add_le_add hF hG
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- Weighted lintegrals as lintegrals against `volume.withDensity ω_t²` (no measurability needed). -/
theorem lintegral_mul_shear_eq {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) (t : ℝ)
    (G : Phase d → ℝ≥0∞) :
    ∫⁻ z, G z * ENNReal.ofReal (shearWeight w t z) =
      ∫⁻ z, G z ∂(volume.withDensity fun z => ENNReal.ofReal (shearWeight w t z)) := by
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_shearWeight hw t)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact lintegral_congr fun z => mul_comm _ _

/-- Generic fieldlp step: a pointwise bound by `C J' + C H²` gives the `L^p(ω_t²)` bound. -/
theorem fieldlp_of_majorant {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) {t c₁ B Wm H p : ℝ}
    (hp : 1 ≤ p) (hc₁ : 0 ≤ c₁) (hB : 0 ≤ B) (hWm : 0 ≤ Wm)
    (hmass : ∫⁻ y : Phase d, ENNReal.ofReal (shearWeight w t y) ≤ ENNReal.ofReal Wm)
    {g J : Phase d → ℝ} (hJm : Measurable fun z => ENNReal.ofReal (J z)) (hJ0 : ∀ z, 0 ≤ J z)
    (hpt : ∀ z, g z ≤ c₁ * J z + c₁ * H ^ 2)
    (hJ : ∫⁻ z, ENNReal.ofReal (J z) ^ p * ENNReal.ofReal (shearWeight w t z) ≤
      ENNReal.ofReal (B * H ^ 2) ^ p) :
    ∫⁻ z, ENNReal.ofReal (g z) ^ p * ENNReal.ofReal (shearWeight w t z) ≤
      ENNReal.ofReal ((c₁ * B + c₁ * Wm ^ (1 / p)) * H ^ 2) ^ p := by
  rw [lintegral_mul_shear_eq hw t] at hJ ⊢
  have hm : (volume.withDensity fun z => ENNReal.ofReal (shearWeight w t z)) Set.univ ≤
      ENNReal.ofReal Wm := by
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := lp_of_majorant (c₀ := c₁ * H ^ 2) hp hc₁ (by positivity) (by positivity) hWm
    hJm.aemeasurable hJ0 hpt hJ hm
  have e : c₁ * (B * H ^ 2) + c₁ * H ^ 2 * Wm ^ (1 / p) = (c₁ * B + c₁ * Wm ^ (1 / p)) * H ^ 2 := by
    ring
  rwa [e] at h

/-- Transfer from the weight `ω_t²` to `f_t` (`f_t ≤ C ω_t²`). -/
theorem lintegral_f_le_of_shear {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    (hw : IsAdmissibleWeight w) {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ (G : Phase d → ℝ≥0∞) (B p : ℝ), 0 ≤ B → 0 < p →
      ∫⁻ z, G z * ENNReal.ofReal (shearWeight w t z) ≤ ENNReal.ofReal B ^ p →
      ∫⁻ z, G z * ENNReal.ofReal (f t z) ≤ ENNReal.ofReal (Cf ^ (1 / p) * B) ^ p := by
  obtain ⟨Cf, hCf, hfle⟩ := f_le_shear hw hsol
  refine ⟨Cf, hCf, fun t ht G B p hB hp h => ?_⟩
  calc ∫⁻ z, G z * ENNReal.ofReal (f t z)
      ≤ ∫⁻ z, ENNReal.ofReal Cf * (G z * ENNReal.ofReal (shearWeight w t z)) :=
        lintegral_mono fun z => by
          rw [mul_left_comm]; exact mul_le_mul' le_rfl (hfle t ht z)
    _ = ENNReal.ofReal Cf * ∫⁻ z, G z * ENNReal.ofReal (shearWeight w t z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal Cf * ENNReal.ofReal B ^ p := mul_le_mul' le_rfl h
    _ = _ := ofReal_mul_rpow_eq hCf hB hp

/-- **eq:fieldlp** (l.2287-2304), weight `ω_t²` in `k`: for both ranges, the `L^p` norms in `z_k`
of `∂_{v_k} P_{ik}` and `∂_{v_i} P_{ik}` are `≤ C H²`, uniformly in `z_i = (x, v)` and `t`. -/
theorem fieldder_fieldlp (hd35 : 3 ≤ d ∧ d ≤ 5) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d) (hf : IsWeightedCharSol K w f₀ T f Φ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (χ : Pos d → ℝ) (hχ : IsRadialCutoff χ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀d : ∃ n₀ : ℕ, r₀ = (2 : ℝ) ^ (-(n₀ : ℝ))) (e κ K₀ : ℝ) (hκ : 0 < κ)
    (hαs : 1 + s ≤ alpha d e) {p : ℝ} (hp : 1 ≤ p) (hpd : (alpha d e + 1) * p < d) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ N H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      N ^ (-1 + δ) * H ^ (-alpha d e) ≤ 1 → ∀ t ∈ Icc (0 : ℝ) T, ∀ x v : Pos d,
      ∫⁻ z, ENNReal.ofReal ‖fderiv ℝ (fun v'' => PikU K χ r₀ M N δ H (alpha d e) f Zf t (x, v)
          (z.1, v'')) z.2‖ ^ p * ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal (C * H ^ 2) ^ p ∧
      ∫⁻ z, ENNReal.ofReal ‖fderiv ℝ (fun v'' => PikU K χ r₀ M N δ H (alpha d e) f Zf t (x, v'')
          z) v‖ ^ p * ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal (C * H ^ 2) ^ p ∧
      ∀ u ∈ Icc (max (t - H) 0) t, u < t →
        ∫⁻ z, ENNReal.ofReal ‖fderiv ℝ (fun v'' => PikE K χ r₀ M N δ H (alpha d e) f Zf t u
            (x, v) (z.1, v'')) z.2‖ ^ p * ENNReal.ofReal (shearWeight w t z) ≤
          ENNReal.ofReal (C * H ^ 2) ^ p ∧
        ∫⁻ z, ENNReal.ofReal ‖fderiv ℝ (fun v'' => PikE K χ r₀ M N δ H (alpha d e) f Zf t u
            (x, v'') z) v‖ ^ p * ENNReal.ofReal (shearWeight w t z) ≤
          ENNReal.ofReal (C * H ^ 2) ^ p := by
  intro δ hδ0 hδ1
  have hd : 2 ≤ d := by omega
  have hr₀1 : r₀ ≤ 1 := by
    obtain ⟨n₀, rfl⟩ := hr₀d
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  obtain ⟨C₁, hC₁, hmaj⟩ := fieldder_majorant hd35 K s hs0 hKreg CK hK hrange w f₀ hw hf₀ T hT f Φ
    hf Zf hZ χ hχ r₀ hr₀ hr₀d e κ K₀ hκ hαs δ hδ0 hδ1
  obtain ⟨B, hB, hJp⟩ := fieldlp_Jprime (K₀ := K₀) hd35 hKreg hs0 hK hrange hw hf hZ hκ hr₀1 hp hpd
  obtain ⟨Wm, hWm, hmass⟩ := shearWeight_mass_le hw
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hKreg hs0 hK hrange hw hf hZ
  refine ⟨C₁ * B + C₁ * Wm ^ (1 / p), by positivity,
    fun N H M hR hNH t ht x v => ?_⟩
  obtain ⟨hN, hH, hM, -, -⟩ := fieldlp_regime hκ hR
  set α := alpha d e with hαdef
  have hJm : Measurable fun z => ENNReal.ofReal (Jprime N δ H α M r₀ Zf t (x, v) z) := by
    have hj := gPrime_flow_joint (N := N) (δ := δ) (H := H) (α := α) (r₀ := r₀) hM hfc t (x, v)
    have hm := hj.measurable.ennreal_ofReal.lintegral_prod_right'
      (ν := volume.restrict (Ioc (max (t - H) 0) t))
    have e : (fun z => ENNReal.ofReal (Jprime N δ H α M r₀ Zf t (x, v) z)) = fun z =>
        ∫⁻ u in Ioc (max (t - H) 0) t, ENNReal.ofReal
          (gPrime N δ H α M r₀ (t - u) (flowAt Zf u t (x, v)) (flowAt Zf u t z)) :=
      funext fun z => ofReal_Jprime hN hH hM hfc ht.1 (x, v) z
    rw [e]; exact hm
  have hJ0 : ∀ z, 0 ≤ Jprime N δ H α M r₀ Zf t (x, v) z := fun z => Jprime_nonneg hN hH hM ht.1 _ _
  have hJ := hJp δ N H M hR hNH t ht (x, v)
  have hC₁0 := hC₁.le
  have key := fun {g : Phase d → ℝ} (hpt : ∀ z, g z ≤ C₁ * Jprime N δ H α M r₀ Zf t (x, v) z +
      C₁ * H ^ 2) => fieldlp_of_majorant hw hp hC₁0 hB hWm (hmass t) hJm hJ0 hpt hJ
  have hH2 : 0 ≤ C₁ * H ^ 2 := by positivity
  refine ⟨key fun z => ?_, key fun z => ?_, fun u hu hut => ⟨key fun z => ?_, key fun z => ?_⟩⟩
  · have h := (hmaj N H M hR t ht x v z.1 z.2).1
    simp only [Prod.mk.eta] at h
    linarith
  · have h := (hmaj N H M hR t ht x v z.1 z.2).2.1
    simpa only [Prod.mk.eta] using h
  · have h := ((hmaj N H M hR t ht x v z.1 z.2).2.2 u hu hut).1
    simp only [Prod.mk.eta] at h
    linarith
  · have h := ((hmaj N H M hR t ht x v z.1 z.2).2.2 u hu hut).2
    simpa only [Prod.mk.eta] using h

end KineticRiesz.Impl.LaneC.LemFieldderAux
