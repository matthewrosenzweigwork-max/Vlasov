module

public import KineticRiesz.Impl.LaneC.LemFieldderLp

/-!
# lem:fieldder, node eq:fieldlp (l.2287-2304): `‖J'(a,·)‖_{L^p(ω_t²)} ≤ C H²`

`J'(a,z) = ∫_{t₀}^t g'_{t-u}(a(u), z(u)) du` with `t - t₀ ≤ H`. Hölder on the window gives
`J'^p ≤ H^{p-1} ∫ g'^p du`; Tonelli and `gPrime_flow_Lp_le` give `∫ J'^p ω_t² ≤ H^{p-1}·H·(CH)^p
= (C H²)^p`. This is the `J'` form of eq:fieldlp ("Minkowski in `w` gives eq:fieldlp", l.2304).

Helper-level hypotheses (discharged by the provider): `0 < κ`, `r₀ ≤ 1`, `1 ≤ p`,
`(α+1) p < d` (`p₀ < d/(α+1)`, l.2286) and `N^{-1+δ} H^{-α} ≤ 1` (l.2302-2303).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

/-- `H^{p-1} ((CH)^p H) = (C H²)^p`. -/
theorem fieldlp_power_eq {C H p : ℝ} (hC : 0 ≤ C) (hH : 0 < H) :
    H ^ (p - 1) * ((C * H) ^ p * H) = (C * H ^ 2) ^ p := by
  have h2 : (H ^ 2) ^ p = H ^ p * H ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le, ← Real.rpow_add hH]; ring_nf
  rw [Real.mul_rpow hC hH.le, Real.mul_rpow hC (sq_nonneg H), h2, Real.rpow_sub_one hH.ne']
  field_simp

/-- The `ShiftRegime` facts used by eq:fieldlp. -/
theorem fieldlp_regime {e κ K₀ r₀ δ N H M : ℝ} (hκ : 0 < κ)
    (hR : ShiftRegime d e κ K₀ r₀ δ N H M) :
    0 < N ∧ 0 < H ∧ 0 < M ∧ 1 < alpha d e ∧
      ∀ L, M ≤ L → deltaL N δ H (alpha d e) L ≤ 1 := by
  obtain ⟨hN2, hrho1, hrho2, -, -, hMlow, hMH, -, -, hδM, -, -⟩ := hR
  have hN : 0 < N := by linarith
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hN _) hMlow
  have hα1 : 1 < alpha d e := by
    have e1 : rho d e = d - alpha d e := rfl
    rw [e1] at hrho1 hrho2
    nlinarith
  have hH : 0 < H := hM.trans_le hMH
  refine ⟨hN, hH, hM, hα1, fun L hML => ?_⟩
  have hNk : N ^ (-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  refine le_trans ?_ (hδM.trans hNk)
  unfold deltaL
  have := Real.rpow_pos_of_pos hN (-1 + δ)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hM hML (by linarith))
    (by positivity)

/-- eq:fieldlp, `J'` form: `∫ J'(a,z)^p ω_t²(z) dz ≤ (C H²)^p`, uniformly in `a` and `t ∈ [0,T]`. -/
theorem fieldlp_Jprime (hd35 : 3 ≤ d ∧ d ≤ 5) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {e κ K₀ r₀ p : ℝ}
    (hκ : 0 < κ) (hr₀1 : r₀ ≤ 1) (hp : 1 ≤ p) (hpd : (alpha d e + 1) * p < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ N H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M →
      N ^ (-1 + δ) * H ^ (-alpha d e) ≤ 1 → ∀ t ∈ Icc (0 : ℝ) T, ∀ a : Phase d,
      ∫⁻ z, ENNReal.ofReal (Jprime N δ H (alpha d e) M r₀ Z t a z) ^ p *
          ENNReal.ofReal (shearWeight w t z) ≤ ENNReal.ofReal (C * H ^ 2) ^ p := by
  have hd : 2 ≤ d := by omega
  have hp0 : 0 < p := by linarith
  have hq : alpha d e + 1 < d / p := by rw [lt_div_iff₀ hp0]; exact hpd
  obtain ⟨C, hC, hflow⟩ := gPrime_flow_Lp_le hd hK2 hs hKb hr hw hsol hZ hp hq
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨C, hC, fun δ N H M hR hNH t ht a => ?_⟩
  obtain ⟨hN, hH, hM, hα1, hδL⟩ := fieldlp_regime hκ hR
  set α := alpha d e with hαdef
  set t₀ := max (t - H) 0 with ht₀def
  have ht₀H : t - t₀ ≤ H := by linarith [le_max_left (t - H) 0]
  set W : Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (shearWeight w t z) with hW
  have hWm : Measurable W := measurable_shearWeight hw t
  set g : Phase d → ℝ → ℝ≥0∞ := fun z u => ENNReal.ofReal
    (gPrime N δ H α M r₀ (t - u) (flowAt Z u t a) (flowAt Z u t z)) with hg
  have hgu : ∀ z, Measurable (g z) := fun z =>
    (gPrime_flow_continuous hM hfc t a z).measurable.ennreal_ofReal
  have hj := gPrime_flow_joint (N := N) (δ := δ) (H := H) (α := α) (r₀ := r₀) hM hfc t a
  have hm' : Measurable fun q : Phase d × ℝ => g q.1 q.2 ^ p * W q.1 :=
    (hj.measurable.ennreal_ofReal.pow_const _).mul (hWm.comp measurable_fst)
  have hvol : volume (Ioc t₀ t) ≤ ENNReal.ofReal H := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_le_ofReal ht₀H
  have hfin : volume (Ioc t₀ t) ^ (p - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) measure_Ioc_lt_top.ne
  calc ∫⁻ z, ENNReal.ofReal (Jprime N δ H α M r₀ Z t a z) ^ p * W z
      = ∫⁻ z, (∫⁻ u in Ioc t₀ t, g z u) ^ p * W z := by
        refine lintegral_congr fun z => ?_
        rw [ofReal_Jprime hN hH hM hfc ht.1 a z]
    _ ≤ ∫⁻ z, (volume (Ioc t₀ t) ^ (p - 1) * ∫⁻ u in Ioc t₀ t, g z u ^ p) * W z := by
        refine lintegral_mono fun z => mul_le_mul' ?_ le_rfl
        have h := lintegral_rpow_le_mass_mul (μ := volume.restrict (Ioc t₀ t))
          (hgu z).aemeasurable hp
        rwa [Measure.restrict_apply_univ] at h
    _ = volume (Ioc t₀ t) ^ (p - 1) * ∫⁻ z, ∫⁻ u in Ioc t₀ t, g z u ^ p * W z := by
        rw [← lintegral_const_mul' _ _ hfin]
        refine lintegral_congr fun z => ?_
        rw [lintegral_mul_const _ ((hgu z).pow_const _), mul_assoc]
    _ = volume (Ioc t₀ t) ^ (p - 1) * ∫⁻ u in Ioc t₀ t, ∫⁻ z, g z u ^ p * W z := by
        rw [lintegral_lintegral_swap (f := fun z u => g z u ^ p * W z) hm'.aemeasurable]
    _ ≤ volume (Ioc t₀ t) ^ (p - 1) * ∫⁻ _u in Ioc t₀ t, ENNReal.ofReal (C * H) ^ p := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_)
        have huI : u ∈ Icc (0 : ℝ) T :=
          ⟨(le_max_right _ _).trans hu.1.le, hu.2.trans ht.2⟩
        exact hflow N δ H M r₀ hN hH hM hr₀1 hα1 hNH hδL t ht u huI hu.2
          (by linarith [hu.1]) a
    _ = volume (Ioc t₀ t) ^ (p - 1) * (ENNReal.ofReal (C * H) ^ p * volume (Ioc t₀ t)) := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal H ^ (p - 1) * (ENNReal.ofReal (C * H) ^ p * ENNReal.ofReal H) := by
        refine mul_le_mul' (ENNReal.rpow_le_rpow hvol (by linarith)) (mul_le_mul' le_rfl hvol)
    _ = ENNReal.ofReal (C * H ^ 2) ^ p := by
        rw [ENNReal.ofReal_rpow_of_nonneg hH.le (by linarith),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          fieldlp_power_eq hC hH]

end KineticRiesz.Impl.LaneC.LemFieldderAux
