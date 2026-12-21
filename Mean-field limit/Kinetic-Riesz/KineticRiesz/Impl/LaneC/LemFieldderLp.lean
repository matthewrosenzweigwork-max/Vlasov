module

public import KineticRiesz.Impl.LaneC.LemFieldderLpW

/-!
# lem:fieldder, node eq:fieldlp (l.2287-2304): `‖J'(a, ·)‖_{L^{p}(ω_t²)} ≤ C H²`

`gPrime_Lp_le`: in time-`w` coordinates `‖g'_σ(b, ·)‖_{L^p(ω_u²)} ≤ C H` (l.2290-2303).
`gPrime_flow_Lp_le`: the same along the flow (`ω_t² ≤ C ω_u² ∘ Z_{u,t}` and the change of variables).
`fieldlp_Jprime`: "Minkowski in `w` gives eq:fieldlp" (l.2304); here Hölder on the window `(t₀, t]`
of length `≤ H` (`lintegral_rpow_le_mass_mul`) and Tonelli give `∫ J'(a,z)^p ω_t²(z) dz ≤ (C H²)^p`.

Exponent: `1 ≤ p` and `(α + 1) p < d` (`p₀ < d/(α+1)`, l.2286).
Helper-level hypotheses (discharged by the provider): `0 < κ`, `r₀ ≤ 1`, and `N^{-1+δ} H^{-α} ≤ 1`
(stated in the source at l.2302-2303; it is the exponent inequality `αq < 1` of eq:commonpowers).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

theorem measurable_fA (H α : ℝ) (m : ℕ) (b : Phase d) : Measurable (fA H α m b) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul
    ((continuous_posMaj _).measurable.comp (by fun_prop)))

theorem measurable_fB (N δ H α : ℝ) (m : ℕ) (b : Phase d) : Measurable (fB N δ H α m b) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul
    (((continuous_posMaj _).measurable.comp (by fun_prop)).mul
      ((continuous_bandMaj _).measurable.comp (by fun_prop))))

/-- The fixed-time bound `‖g'_σ(b,·)‖_{L^p(ω_u²)} ≤ C H`. -/
theorem gPrime_Lp_le (hd : 2 ≤ d) {w : Phase d → ℝ} (hw : IsAdmissibleWeight w) {p α : ℝ}
    (hp : 1 ≤ p) (hq : α + 1 < d / p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N δ H M r₀ σ u : ℝ) (b : Phase d), 0 < N → 0 < H → 0 < M → r₀ ≤ 1 →
      0 ≤ σ → σ ≤ H → 1 < α → N ^ (-1 + δ) * H ^ (-α) ≤ 1 →
      (∀ L, M ≤ L → deltaL N δ H α L ≤ 1) →
      (∫⁻ y, ENNReal.ofReal (gPrime N δ H α M r₀ σ b y) ^ p ∂(volume.withDensity fun y =>
          ENNReal.ofReal (shearWeight w u y))) ^ (1 / p) ≤ ENNReal.ofReal (C * H) := by
  obtain ⟨Wm, hWm, hmass⟩ := shearWeight_mass_le hw
  obtain ⟨A₁, hA₁, hfA⟩ := fA_Lp_le hd hw
  obtain ⟨A₂, hA₂, hfB⟩ := fB_Lp_le hw
  set q : ℝ := (d : ℝ) / p - α - 1 with hqdef
  have hq0 : 0 < q := by rw [hqdef]; linarith
  set c₁ : ℝ := 2 * (A₁ * 3 ^ d) ^ (1 / p) with hc₁def
  set c₂ : ℝ := (A₂ * 9 ^ d) ^ (1 / p) with hc₂def
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hgeo : 0 < 1 - (2 : ℝ) ^ (-q) := by
    have : (2 : ℝ) ^ (-q) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  refine ⟨Wm ^ (1 / p) + (c₁ + c₂) * (1 / (1 - (2 : ℝ) ^ (-q))), by positivity,
    fun N δ H M r₀ σ u b hN hH hM hr₀ hσ hσH hα1 hNH hδ1 => ?_⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨n, hn⟩ := exists_dyadic_bound hM
  set S := (Finset.range n).filter
    (fun m : ℕ => M ≤ (2 : ℝ) ^ (-(m : ℝ)) ∧ (2 : ℝ) ^ (-(m : ℝ)) ≤ r₀) with hS
  set μ : Measure (Phase d) := volume.withDensity fun y => ENNReal.ofReal (shearWeight w u y)
    with hμ
  have hsum : AEMeasurable (fun y => ∑ m ∈ S, (fA H α m b y + fB N δ H α m b y)) μ := by
    have h := Finset.aemeasurable_sum S
      (fun m _ => ((measurable_fA H α m b).add (measurable_fB N δ H α m b)).aemeasurable (μ := μ))
    convert h using 1
    ext y; simp [Finset.sum_apply]
  have h1 : (∫⁻ y, ENNReal.ofReal (gPrime N δ H α M r₀ σ b y) ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ y, (((fun _ => ENNReal.ofReal H) +
        fun y => ∑ m ∈ S, (fA H α m b y + fB N δ H α m b y)) : Phase d → ℝ≥0∞) y ^ p ∂μ) ^
        (1 / p) := by
    refine ENNReal.rpow_le_rpow (lintegral_mono fun y => ENNReal.rpow_le_rpow ?_ hp0.le)
      (by positivity)
    exact ofReal_gPrime_le hN hH hσ hσH hr₀ hn b y
  have h2 := ENNReal.lintegral_Lp_add_le (μ := μ) (f := fun _ => ENNReal.ofReal H)
    aemeasurable_const hsum hp
  have hconst : (∫⁻ _y, ENNReal.ofReal H ^ p ∂μ) ^ (1 / p) ≤ ENNReal.ofReal (H * Wm ^ (1 / p)) := by
    have hint : ∫⁻ y, ENNReal.ofReal ((fun _ : Phase d => (1 : ℝ)) y) ∂μ ≤ ENNReal.ofReal Wm := by
      rw [hμ, lintegral_withDensity_ofReal hw u measurable_const]
      simpa only [ENNReal.ofReal_one, one_mul] using hmass u
    have h := lintegral_ofReal_mul_rpow_le (μ := μ) (F := fun _ : Phase d => (1 : ℝ))
      (fun _ => zero_le_one) (fun _ => le_rfl) hH.le hWm hp hint
    simpa only [mul_one] using h
  have h3 := lintegral_Lp_finset_sum_le (μ := μ) S
    (fun m y => fA H α m b y + fB N δ H α m b y)
    (fun m _ => ((measurable_fA H α m b).add (measurable_fB N δ H α m b)).aemeasurable) hp
  have h4 : ∀ m ∈ S, (∫⁻ y, (fA H α m b y + fB N δ H α m b y) ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (c₁ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q) +
        c₂ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q)) := by
    intro m hm
    have hmS := (Finset.mem_filter.1 hm).2
    have hL : 0 < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
    have hadd := ENNReal.lintegral_Lp_add_le (μ := μ) (measurable_fA H α m b).aemeasurable
      (measurable_fB N δ H α m b).aemeasurable hp
    have hA := hfA H α u p m b hH.le hp
    have hB := hfB N δ H α u p m b hN hH hp
    have hband := band_scale_le (D := (d : ℝ) / p) hN hH (by linarith) hL (hmS.2.trans hr₀) hNH
      (hδ1 _ hmS.1) (by linarith)
    have hB' : ENNReal.ofReal ((A₂ * 9 ^ d) ^ (1 / p) *
        (((2 : ℝ) ^ (-(m : ℝ))) ^ ((d : ℝ) / p - α) *
          deltaL N δ H α ((2 : ℝ) ^ (-(m : ℝ))) ^ ((d : ℝ) / p - 1))) ≤
        ENNReal.ofReal (c₂ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hband hc₂)
    calc (∫⁻ y, (fA H α m b y + fB N δ H α m b y) ^ p ∂μ) ^ (1 / p)
        = (∫⁻ y, (fA H α m b + fB N δ H α m b) y ^ p ∂μ) ^ (1 / p) := rfl
      _ ≤ _ := hadd
      _ ≤ ENNReal.ofReal (c₁ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q)) +
          ENNReal.ofReal (c₂ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q)) := add_le_add hA (hB.trans hB')
      _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  calc (∫⁻ y, ENNReal.ofReal (gPrime N δ H α M r₀ σ b y) ^ p ∂μ) ^ (1 / p)
      ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ ENNReal.ofReal (H * Wm ^ (1 / p)) + ∑ m ∈ S, ENNReal.ofReal
          (c₁ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q) + c₂ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q)) :=
        add_le_add hconst (h3.trans (Finset.sum_le_sum h4))
    _ = ENNReal.ofReal (H * Wm ^ (1 / p) + ∑ m ∈ S,
          (c₁ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q) + c₂ * (H * ((2 : ℝ) ^ (-(m : ℝ))) ^ q))) := by
        rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun m _ => by positivity),
          ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (fieldlp_sum_le hH.le hc₁ hc₂ hq0 p S)

/-- `ofReal X · (ofReal Y)^p = (ofReal (X^{1/p} Y))^p`. -/
theorem ofReal_mul_rpow_eq {X Y p : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hp : 0 < p) :
    ENNReal.ofReal X * ENNReal.ofReal Y ^ p = ENNReal.ofReal (X ^ (1 / p) * Y) ^ p := by
  rw [ENNReal.ofReal_rpow_of_nonneg (x := X ^ (1 / p) * Y) (by positivity) hp.le,
    ENNReal.ofReal_rpow_of_nonneg hY hp.le,
    ← ENNReal.ofReal_mul hX, Real.mul_rpow (by positivity) hY, ← Real.rpow_mul hX,
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- From an `L^p` norm bound to a bound on `∫ g^p`. -/
theorem lintegral_le_of_rpow_le {I B : ℝ≥0∞} {p : ℝ} (hp : 0 < p) (h : I ^ (1 / p) ≤ B) :
    I ≤ B ^ p := by
  calc I = (I ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ B ^ p := ENNReal.rpow_le_rpow h hp.le

section Flow

variable {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- The fixed-time bound along the flow: `∫ g'_{t-u}(a(u), z(u))^p ω_t²(z) dz ≤ (C H)^p`. -/
theorem gPrime_flow_Lp_le (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {p α : ℝ}
    (hp : 1 ≤ p) (hq : α + 1 < d / p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N δ H M r₀ : ℝ), 0 < N → 0 < H → 0 < M → r₀ ≤ 1 → 1 < α →
      N ^ (-1 + δ) * H ^ (-α) ≤ 1 → (∀ L, M ≤ L → deltaL N δ H α L ≤ 1) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T, u ≤ t → t - u ≤ H → ∀ a : Phase d,
      ∫⁻ z, ENNReal.ofReal (gPrime N δ H α M r₀ (t - u) (flowAt Z u t a) (flowAt Z u t z)) ^ p *
          ENNReal.ofReal (shearWeight w t z) ≤ ENNReal.ofReal (C * H) ^ p := by
  obtain ⟨Cw, hCw, hCwle⟩ := shearWeight_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Kc, hKc, hKcle⟩ := lintegral_flowAt_le hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨C₀, hC₀, hg⟩ := gPrime_Lp_le hd hw hp hq
  have hp0 : 0 < p := by linarith
  set X : ℝ := Kc.toReal * Cw with hX
  have hX0 : 0 ≤ X := by positivity
  refine ⟨X ^ (1 / p) * C₀, by positivity, fun N δ H M r₀ hN hH hM hr₀ hα1 hNH hδ1 t ht u hu hut
    htu a => ?_⟩
  have hM' := hM
  set b := flowAt Z u t a
  have hgm : Measurable fun y : Phase d => ENNReal.ofReal (gPrime N δ H α M r₀ (t - u) b y) ^ p :=
    ((continuous_gPrime hM).comp (continuous_const.prodMk (continuous_const.prodMk
      continuous_id))).measurable.ennreal_ofReal.pow_const _
  have hsw : Measurable fun y : Phase d => shearWeight w u y := by
    unfold shearWeight; exact hw.2.1.continuous.measurable.comp (by fun_prop)
  have hG : Measurable fun y : Phase d => ENNReal.ofReal (gPrime N δ H α M r₀ (t - u) b y) ^ p *
      ENNReal.ofReal (Cw * shearWeight w u y) :=
    hgm.mul (ENNReal.measurable_ofReal.comp (measurable_const.mul hsw))
  have hstat := hg N δ H M r₀ (t - u) u b hN hH hM hr₀ (by linarith) htu hα1 hNH hδ1
  have hstat' := lintegral_le_of_rpow_le hp0 hstat
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_shearWeight hw u) hgm] at hstat'
  calc ∫⁻ z, ENNReal.ofReal (gPrime N δ H α M r₀ (t - u) b (flowAt Z u t z)) ^ p *
          ENNReal.ofReal (shearWeight w t z)
      ≤ ∫⁻ z, ENNReal.ofReal (gPrime N δ H α M r₀ (t - u) b (flowAt Z u t z)) ^ p *
          ENNReal.ofReal (Cw * shearWeight w u (flowAt Z u t z)) :=
        lintegral_mono fun z => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hCwle u hu t ht z))
    _ ≤ Kc * ∫⁻ y, ENNReal.ofReal (gPrime N δ H α M r₀ (t - u) b y) ^ p *
          ENNReal.ofReal (Cw * shearWeight w u y) := hKcle u hu t ht _ hG
    _ = Kc * (ENNReal.ofReal Cw * ∫⁻ y, ((fun y => ENNReal.ofReal (shearWeight w u y)) *
          fun y => ENNReal.ofReal (gPrime N δ H α M r₀ (t - u) b y) ^ p) y) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_congr fun y => ?_
        simp only [Pi.mul_apply]
        rw [ENNReal.ofReal_mul hCw.le]; ring
    _ ≤ Kc * (ENNReal.ofReal Cw * ENNReal.ofReal (C₀ * H) ^ p) := by gcongr
    _ = ENNReal.ofReal X * ENNReal.ofReal (C₀ * H) ^ p := by
        rw [hX, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKc, mul_assoc]
    _ = ENNReal.ofReal (X ^ (1 / p) * C₀ * H) ^ p := by
        rw [ofReal_mul_rpow_eq hX0 (by positivity) hp0, mul_assoc]

end Flow

end KineticRiesz.Impl.LaneC.LemFieldderAux
