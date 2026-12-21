module

public import KineticRiesz.Impl.LaneC.LemFieldderRepeatW2

/-!
# lem:fieldder, node eq:repeat (l.2214-2250)

`sup_{z_i} ∫ J'_{ik} (1 + |x_i - x_k|^{-α}) f_t(z_k) dz_k ≤ C`.

`J'(z_i,z_k) = ∫_{t₀}^t g'_{t-w}(z_i(w), z_k(w)) dw` (`Jprime`). Tonelli swaps `dw` and `dz_k`;
for every `w ∈ (t₀, t)` the inner integral is `≤ C(H + (t-w)^{-b})` (`repeat_perw`), and
`∫_{t₀}^t (H + (t-w)^{-b}) dw ≤ H² + H^{1-b}/(1-b)`. The endpoint `w = t` (`σ = 0`) is a single
point of the `w`-integral, hence Lebesgue-null (`Ioo =ᵐ Ioc`).

Helper-level hypotheses (to be discharged by the provider): `e < 1/2` and `1 < α` (table rows),
`κ > 0`, `r₀ ≤ 1/2` (the provider chooses `rbar ≤ 1/2`), and `H ≤ τ₀` (`H ≤ N^{-κ}`, `N ≥ N₀`).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.Exponents KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.ShiftsAux

variable {d : ℕ}

/-- The `J'` integrand is jointly continuous in `(z, w)`. -/
theorem gPrime_flow_joint {N δ H α M r₀ : ℝ} (hM : 0 < M) {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2) (t : ℝ) (a : Phase d) :
    Continuous fun q : Phase d × ℝ =>
      gPrime N δ H α M r₀ (t - q.2) (flowAt Zf q.2 t a) (flowAt Zf q.2 t q.1) := by
  have g1 : Continuous fun q : Phase d × ℝ => (q.2, t, a) :=
    continuous_snd.prodMk (continuous_const.prodMk continuous_const)
  have g2 : Continuous fun q : Phase d × ℝ => (q.2, t, q.1) :=
    continuous_snd.prodMk (continuous_const.prodMk continuous_fst)
  have h1 : Continuous fun q : Phase d × ℝ => flowAt Zf q.2 t a := hfc.comp g1
  have h2 : Continuous fun q : Phase d × ℝ => flowAt Zf q.2 t q.1 := hfc.comp g2
  exact continuous_gPrime_comp hM (continuous_const.sub continuous_snd) h1 h2

/-- `ofReal J' = ∫⁻_{(t₀,t]} ofReal g'`. -/
theorem ofReal_Jprime {N δ H α M r₀ : ℝ} (hN : 0 < N) (hH : 0 < H) (hM : 0 < M) {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2) {t : ℝ} (ht : 0 ≤ t)
    (a z : Phase d) :
    ENNReal.ofReal (Jprime N δ H α M r₀ Zf t a z) =
      ∫⁻ u in Ioc (max (t - H) 0) t, ENNReal.ofReal
        (gPrime N δ H α M r₀ (t - u) (flowAt Zf u t a) (flowAt Zf u t z)) := by
  have hle : max (t - H) 0 ≤ t := max_le (by linarith) ht
  have hc : Continuous fun u => gPrime N δ H α M r₀ (t - u) (flowAt Zf u t a) (flowAt Zf u t z) :=
    gPrime_flow_continuous hM hfc t a z
  have hJ : Jprime N δ H α M r₀ Zf t a z = ∫ u in Ioc (max (t - H) 0) t,
      gPrime N δ H α M r₀ (t - u) (flowAt Zf u t a) (flowAt Zf u t z) := by
    unfold Jprime; exact intervalIntegral.integral_of_le hle
  rw [hJ]
  refine ofReal_integral_eq_lintegral_ofReal
    ((hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self) ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu =>
    gPrime_nonneg hN hH hM (by linarith [hu.2]) _ _)

/-- Tonelli for `J'`: `∫ ofReal J'(a,z) G F dz = ∫_{(t₀,t]} ∫ ofReal g'(…) G F dz du`. -/
theorem Jprime_swap {N δ H α M r₀ : ℝ} (hN : 0 < N) (hH : 0 < H) (hM : 0 < M) {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hfc : Continuous fun q : ℝ × ℝ × Phase d => flowAt Zf q.1 q.2.1 q.2.2) {t : ℝ} (ht : 0 ≤ t)
    (a : Phase d) {G F : Phase d → ℝ≥0∞} (hG : Measurable G) (hF : Measurable F) :
    ∫⁻ z, ENNReal.ofReal (Jprime N δ H α M r₀ Zf t a z) * G z * F z =
      ∫⁻ u in Ioc (max (t - H) 0) t, ∫⁻ z, ENNReal.ofReal
        (gPrime N δ H α M r₀ (t - u) (flowAt Zf u t a) (flowAt Zf u t z)) * G z * F z := by
  have hj := gPrime_flow_joint (N := N) (δ := δ) (H := H) (α := α) (r₀ := r₀) hM hfc t a
  have hm' : Measurable fun q : Phase d × ℝ => ENNReal.ofReal
      (gPrime N δ H α M r₀ (t - q.2) (flowAt Zf q.2 t a) (flowAt Zf q.2 t q.1)) * G q.1 * F q.1 :=
    (hj.measurable.ennreal_ofReal.mul (hG.comp measurable_fst)).mul (hF.comp measurable_fst)
  rw [← lintegral_lintegral_swap (f := fun z u => ENNReal.ofReal
      (gPrime N δ H α M r₀ (t - u) (flowAt Zf u t a) (flowAt Zf u t z)) * G z * F z)
    hm'.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hu : Measurable fun u => ENNReal.ofReal
      (gPrime N δ H α M r₀ (t - u) (flowAt Zf u t a) (flowAt Zf u t z)) :=
    (gPrime_flow_continuous hM hfc t a z).measurable.ennreal_ofReal
  rw [ofReal_Jprime hN hH hM hfc ht a z, ← lintegral_mul_const _ hu,
    ← lintegral_mul_const _ (hu.mul_const _)]

theorem fieldder_repeat (hd35 : 3 ≤ d ∧ d ≤ 5) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {e κ K₀ r₀ : ℝ}
    (he : e < 1 / 2) (hα1 : 1 < alpha d e) (hκ : 0 < κ) (hr₀2 : r₀ ≤ 1 / 2) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ N H M : ℝ, ShiftRegime d e κ K₀ r₀ δ N H M → H ≤ τ₀ →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ a : Phase d,
      ∫⁻ z, ENNReal.ofReal (Jprime N δ H (alpha d e) M r₀ Z t a z) *
          ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-alpha d e)) * ENNReal.ofReal (f t z) ≤
        ENNReal.ofReal C := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨b, hb0, hb1, τ₀, hτ₀, C1, hC10, hper⟩ :=
    repeat_perw hd35 hK2 hs hKb hr hw hsol hZ he hα1 hκ hr₀2 (K₀ := K₀)
  obtain ⟨-, hfc, -, -⟩ := flowAt_regular hd2 hK2 hs hKb hr hw hsol hZ
  refine ⟨τ₀, hτ₀, C1 * (1 + 1 / (1 - b)), by
    have : 0 < 1 - b := by linarith
    positivity, fun δ N H M hR hHτ t ht a => ?_⟩
  set α := alpha d e with hαdef
  have hN2 : 2 ≤ N := hR.1
  have hM : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hR.2.2.2.2.2.1
  have hH : 0 < H := hM.trans_le hR.2.2.2.2.2.2.1
  have hH1 : H ≤ 1 := hR.2.2.2.2.2.2.2.1.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  set t₀ := max (t - H) 0 with ht₀def
  have ht₀ : t₀ ≤ t := max_le (by linarith) ht.1
  have ht₀H : t - t₀ ≤ H := by linarith [le_max_left (t - H) 0]
  have hGm : Measurable fun z : Phase d => ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add
      ((measurable_const.sub measurable_fst).norm.pow_const _))
  have hFm : Measurable fun z : Phase d => ENNReal.ofReal (f t z) :=
    ENNReal.measurable_ofReal.comp (hsol.regular t ht).1.continuous.measurable
  have step1 := Jprime_swap (N := N) (δ := δ) (α := α) (M := M) (r₀ := r₀) (by linarith) hH hM
    hfc ht.1 a hGm hFm
  have hlag := lintegral_lag_rpow_le ht₀ ht₀H hb1
  have hlagm : Measurable fun u : ℝ => ENNReal.ofReal ((t - u) ^ (-b)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const _)
  refine (le_of_eq step1).trans ?_
  rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  calc ∫⁻ u in Ioo t₀ t, ∫⁻ z, ENNReal.ofReal
          (gPrime N δ H α M r₀ (t - u) (flowAt Z u t a) (flowAt Z u t z)) *
            ENNReal.ofReal (1 + ‖a.1 - z.1‖ ^ (-α)) * ENNReal.ofReal (f t z)
      ≤ ∫⁻ u in Ioo t₀ t, (ENNReal.ofReal (C1 * H) + ENNReal.ofReal C1 *
          ENNReal.ofReal ((t - u) ^ (-b))) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have huI : u ∈ Icc (0 : ℝ) T :=
          ⟨(le_max_right _ _).trans hu.1.le, hu.2.le.trans ht.2⟩
        have hb := hper δ N H M hR hHτ t ht u huI hu.2
          (by linarith [le_max_left (t - H) 0, hu.1]) a
        refine hb.trans ?_
        rw [mul_add, ← ENNReal.ofReal_mul hC10]
        exact ENNReal.ofReal_add_le
    _ ≤ ∫⁻ u in Ioc t₀ t, (ENNReal.ofReal (C1 * H) + ENNReal.ofReal C1 *
          ENNReal.ofReal ((t - u) ^ (-b))) := lintegral_mono_set Ioo_subset_Ioc_self
    _ = ENNReal.ofReal (C1 * H) * volume (Ioc t₀ t) +
          ENNReal.ofReal C1 * ∫⁻ u in Ioc t₀ t, ENNReal.ofReal ((t - u) ^ (-b)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul _ hlagm]
    _ ≤ ENNReal.ofReal (C1 * H) * ENNReal.ofReal H +
          ENNReal.ofReal C1 * ENNReal.ofReal (H ^ (1 - b) / (1 - b)) := by
        rw [Real.volume_Ioc]
        gcongr
    _ ≤ ENNReal.ofReal (C1 * (1 + 1 / (1 - b))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC10,
          ← ENNReal.ofReal_add (by positivity) (by
            have : 0 < 1 - b := by linarith
            positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1b : 0 < 1 - b := by linarith
        have hHb : H ^ (1 - b) ≤ 1 := Real.rpow_le_one hH.le hH1 h1b.le
        have e1 : H ^ (1 - b) / (1 - b) ≤ 1 / (1 - b) :=
          div_le_div_of_nonneg_right hHb h1b.le
        have e2 : C1 * H * H ≤ C1 := by
          have : H * H ≤ 1 := by nlinarith
          nlinarith
        have e3 := mul_le_mul_of_nonneg_left e1 hC10
        nlinarith

end KineticRiesz.Impl.LaneC.LemFieldderAux
