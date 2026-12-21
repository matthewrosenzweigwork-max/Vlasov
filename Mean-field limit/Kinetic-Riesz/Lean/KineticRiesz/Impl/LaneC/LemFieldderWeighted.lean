module

public import KineticRiesz.Impl.LaneC.LemFieldderRow
public import KineticRiesz.Impl.LaneC.LemFieldderHit
public import KineticRiesz.Impl.LaneC.LemFieldderVelJacU
public import KineticRiesz.Impl.LaneC.LemFieldderEuclid

/-!
# sec:geometry eq:weighted (S5), unshifted

Consumer: lem:fieldder, the `n = j` terms ("use eq:weighted in `j` with `y = x_l`", l.2268-2271).
For `τ = t-u ∈ [0, τ₀]`:
`∫ 1{|X_{u,t}(z) - y| ≤ 2r} (1 + |x - y'|^{-α}) ω_t(z) dz ≤ C r^d (r+τ)^{-α}`.
Route: the change of variables `z ↦ (x, (x - X_{u,t}(z))/τ)` is 2-antilipschitz (`flowAt_row`).
The weight is bounded by the envelope at the new velocity. Then use Fubini, the ball bound and
the velocity average (`LemFieldderEuclid`).
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- The model integral: `∫ 1{|x - τ v - y| ≤ 2r} (1 + |x-y'|^{-α}) m(v) ≤ Cg r^d (r+τ)^{-α}`. -/
theorem model_weighted_bound {α : ℝ} (hα0 : 0 ≤ α) (hαd : α < d) {m : Pos d → ℝ}
    (hmm : Measurable m) {M M1 : ℝ} (hmb : ∀ v, 0 ≤ m v ∧ m v ≤ M) (hmi : Integrable m)
    (hmI : ∫ v, m v ≤ M1) (Tm : ℝ) (hTm : 0 ≤ Tm) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (y y' : Pos d) (τ r : ℝ), 0 ≤ τ → τ ≤ Tm → 0 < r → r ≤ 1 →
      ∫⁻ p : Phase d, (closedBall y (2 * r)).indicator 1 (p.1 - τ • p.2) *
          ENNReal.ofReal (1 + ‖p.1 - y'‖ ^ (-α)) * ENNReal.ofReal (m p.2) ≤
        ENNReal.ofReal (Cg * r ^ d * (r + τ) ^ (-α)) := by
  obtain ⟨Cb, hCb0, hCb⟩ := ball_rpow_bound (d := d) hα0 hαd
  obtain ⟨Cv, hCv0, hCv⟩ := vel_avg_bound hα0 hαd hmm hmb hmi hmI
  have hM10 : 0 ≤ M1 := (integral_nonneg fun v => (hmb v).1).trans hmI
  set vB := (volume (ball (0 : Pos d) 1)).toReal with hvB
  have hvBt : volume (ball (0 : Pos d) 1) < ⊤ := measure_ball_lt_top
  have hm1 : ∫⁻ v, ENNReal.ofReal (m v) ≤ ENNReal.ofReal M1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hmi (Eventually.of_forall fun v => (hmb v).1)]
    exact ENNReal.ofReal_le_ofReal hmI
  refine ⟨M1 * vB * 2 ^ d * (1 + Tm) ^ α + Cb * Cv, by positivity,
    fun y y' τ r hτ hτT hr hr1 => ?_⟩
  set F : Pos d → Pos d → ℝ≥0∞ := fun v x => (closedBall (y + τ • v) (2 * r)).indicator 1 x *
    ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) with hF
  have hgm : Measurable fun x : Pos d => ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add
      ((measurable_id.sub_const _).norm.pow_const _))
  -- inner integral in `x` at fixed `v`
  have hinner : ∀ v, ∫⁻ x, F v x ≤
      ENNReal.ofReal (vB * 2 ^ d * r ^ d + Cb * r ^ d * (r + ‖(y - y') + τ • v‖) ^ (-α)) := by
    intro v
    have e : ∀ x, F v x = (closedBall (y + τ • v) (2 * r)).indicator
        (fun x => ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α))) x := by
      intro x
      simp only [hF, indicator, Pi.one_apply]
      split_ifs <;> simp
    simp_rw [e]
    rw [lintegral_indicator measurableSet_closedBall]
    have hsplit : ∀ x, ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) =
        1 + ENNReal.ofReal (‖x - y'‖ ^ (-α)) := fun x => by
      rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one]
    simp_rw [hsplit]
    rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul,
      Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_toReal hvBt.ne, ← hvB, ← ENNReal.ofReal_mul (by positivity)]
    have hb := hCb (y + τ • v) y' r hr
    have e2 : ‖y + τ • v - y'‖ = ‖(y - y') + τ • v‖ := by congr 1; abel
    rw [e2] at hb
    refine (add_le_add le_rfl hb).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_pow]; ring
  have hprod : ∫⁻ p : Phase d, (closedBall y (2 * r)).indicator 1 (p.1 - τ • p.2) *
      ENNReal.ofReal (1 + ‖p.1 - y'‖ ^ (-α)) * ENNReal.ofReal (m p.2) =
      ∫⁻ v, ENNReal.ofReal (m v) * ∫⁻ x, F v x := by
    have hmeas : Measurable fun p : Pos d × Pos d => (closedBall y (2 * r)).indicator 1
        (p.1 - τ • p.2) * ENNReal.ofReal (1 + ‖p.1 - y'‖ ^ (-α)) * ENNReal.ofReal (m p.2) :=
      ((((measurable_const.indicator measurableSet_closedBall).comp
        (measurable_fst.sub (measurable_snd.const_smul τ))).mul (hgm.comp measurable_fst)).mul
        (hmm.ennreal_ofReal.comp measurable_snd))
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmeas.aemeasurable]
    refine lintegral_congr fun v => ?_
    have hFm : Measurable fun x => F v x :=
      (measurable_const.indicator measurableSet_closedBall).mul hgm
    rw [← lintegral_const_mul _ hFm]
    refine lintegral_congr fun x => ?_
    have hmem : x - τ • v ∈ closedBall y (2 * r) ↔ x ∈ closedBall (y + τ • v) (2 * r) := by
      simp only [mem_closedBall, dist_eq_norm]
      constructor <;> intro h <;> convert h using 2 <;> abel
    by_cases hx : x ∈ closedBall (y + τ • v) (2 * r)
    · simp only [hF, indicator, Pi.one_apply, hx, hmem.2 hx, if_true]; ring
    · simp only [hF, indicator, Pi.one_apply, hx, (not_congr hmem).2 hx, if_false]; ring
  rw [hprod]
  have hpt : ∀ v, ENNReal.ofReal (m v) * ∫⁻ x, F v x ≤
      ENNReal.ofReal (vB * 2 ^ d * r ^ d) * ENNReal.ofReal (m v) +
      ENNReal.ofReal (Cb * r ^ d) *
        (ENNReal.ofReal (m v) * ENNReal.ofReal ((r + ‖(y - y') + τ • v‖) ^ (-α))) := by
    intro v
    refine (mul_le_mul' le_rfl (hinner v)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_add,
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ Cb * r ^ d)]
    ring
  refine (lintegral_mono hpt).trans ?_
  have hm2 : Measurable fun v => ENNReal.ofReal (m v) *
      ENNReal.ofReal ((r + ‖(y - y') + τ • v‖) ^ (-α)) :=
    hmm.ennreal_ofReal.mul (ENNReal.measurable_ofReal.comp
      ((measurable_const.add ((measurable_const.add (measurable_id.const_smul τ)).norm)).pow_const _))
  rw [lintegral_add_left (hmm.ennreal_ofReal.const_mul _), lintegral_const_mul _ hmm.ennreal_ofReal,
    lintegral_const_mul _ hm2]
  refine (add_le_add (mul_le_mul' le_rfl hm1) (mul_le_mul' le_rfl (hCv (y - y') τ r hτ hr))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- `1 ≤ (1+Tm)^α (r+τ)^{-α}`
  have hrτ : 0 < r + τ := by positivity
  have h1 : 1 ≤ (1 + Tm) ^ α * (r + τ) ^ (-α) := by
    have : (1 + Tm) ^ (-α) ≤ (r + τ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hrτ (by linarith) (by linarith)
    have hp : 0 < (1 + Tm) ^ α := by positivity
    calc (1 : ℝ) = (1 + Tm) ^ α * (1 + Tm) ^ (-α) := by
          rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      _ ≤ (1 + Tm) ^ α * (r + τ) ^ (-α) := mul_le_mul_of_nonneg_left this hp.le
  have hA : 0 ≤ vB * 2 ^ d * r ^ d * M1 := by positivity
  calc vB * 2 ^ d * r ^ d * M1 + Cb * r ^ d * (Cv * (r + τ) ^ (-α))
      ≤ vB * 2 ^ d * r ^ d * M1 * ((1 + Tm) ^ α * (r + τ) ^ (-α)) +
          Cb * r ^ d * (Cv * (r + τ) ^ (-α)) := by nlinarith
    _ = (M1 * vB * 2 ^ d * (1 + Tm) ^ α + Cb * Cv) * r ^ d * (r + τ) ^ (-α) := by ring

/-- **eq:weighted** (sec:geometry, l.2034-2037), unshifted, for lags `0 ≤ t-u ≤ τ₀`. -/
theorem hit_weighted_unshifted (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {α : ℝ} (hα0 : 0 ≤ α)
    (hαd : α < d) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, u ≤ t →
      t - u ≤ τ₀ → ∀ (y y' : Pos d) (r : ℝ), 0 < r → r ≤ 1 →
      ∫⁻ z, (closedBall y (2 * r)).indicator 1 ((flowAt Z u t z).1) *
          ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α)) * ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal (C * r ^ d * (r + (t - u)) ^ (-α)) := by
  obtain ⟨Cr, hCr0, hCr⟩ := flowAt_row hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hD, hc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Cm, Mm, hCm, hMm, hEnv⟩ := KineticRiesz.Impl.LaneB.Vacuum.envelope_L1_Linfty hw
  obtain ⟨m, hmm, hmi, hmb, hmI, hmw⟩ := hEnv (Cr * T) (by positivity)
  obtain ⟨Cg, hCg0, hCg⟩ := model_weighted_bound hα0 hαd hmm hmb hmi hmI T T.2
  obtain ⟨A, hA⟩ := KineticRiesz.Impl.LaneC.PairFlow.lintegral_comp_le_of_antilipschitz d
  refine ⟨1 / (2 * (Cr + 1)), by positivity, ((A * 2 : ℝ≥0) : ℝ) ^ (d + d) * Cg, by positivity,
    fun u hu t ht hut hτ₀ y y' r hr0 hr1 => ?_⟩
  set τ := t - u with hτdef
  have hτ0 : 0 ≤ τ := by linarith
  have hτT : τ ≤ T := by linarith [ht.2, hu.1]
  set G : Phase d → ℝ≥0∞ := fun p => (closedBall y (2 * r)).indicator 1 (p.1 - τ • p.2) *
    ENNReal.ofReal (1 + ‖p.1 - y'‖ ^ (-α)) * ENNReal.ofReal (m p.2) with hG
  have hgm : Measurable fun x : Pos d => ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add
      ((measurable_id.sub_const _).norm.pow_const _))
  have hGm : Measurable G :=
    ((((measurable_const.indicator measurableSet_closedBall).comp
      (measurable_fst.sub (measurable_snd.const_smul τ))).mul (hgm.comp measurable_fst)).mul
      (hmm.ennreal_ofReal.comp measurable_snd))
  -- the change of variables
  set Ψ : Phase d → Phase d := fun z =>
    if τ = 0 then z else (z.1, τ⁻¹ • (z.1 - (flowAt Z u t z).1)) with hΨ
  have hXc : Continuous fun z => flowAt Z u t z :=
    hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  -- domination
  have hdom : ∀ z, (closedBall y (2 * r)).indicator 1 ((flowAt Z u t z).1) *
      ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α)) * ENNReal.ofReal (shearWeight w t z) ≤ G (Ψ z) := by
    intro z
    have key : (Ψ z).1 = z.1 ∧ (Ψ z).1 - τ • (Ψ z).2 = (flowAt Z u t z).1 ∧
        ‖(Ψ z).2 - z.2‖ ≤ Cr * T := by
      by_cases h0 : τ = 0
      · have htu : t = u := by linarith
        have hΨz : Ψ z = z := if_pos h0
        rw [hΨz]
        refine ⟨rfl, ?_, ?_⟩
        · rw [h0, zero_smul, sub_zero, htu, flowAt_self hZ]
        · rw [sub_self, norm_zero]; positivity
      · have hτp : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm h0)
        have hΨz : Ψ z = (z.1, τ⁻¹ • (z.1 - (flowAt Z u t z).1)) := if_neg h0
        rw [hΨz]
        refine ⟨rfl, ?_, ?_⟩
        · show z.1 - τ • τ⁻¹ • (z.1 - (flowAt Z u t z).1) = (flowAt Z u t z).1
          rw [smul_smul, mul_inv_cancel₀ h0, one_smul]; abel
        · show ‖τ⁻¹ • (z.1 - (flowAt Z u t z).1) - z.2‖ ≤ Cr * T
          have hR := (hCr u hu t ht z).2
          have hut' : (u - t) • z.2 = -(τ • z.2) := by rw [hτdef, ← neg_smul, neg_sub]
          have e : τ⁻¹ • (z.1 - (flowAt Z u t z).1) - z.2 =
              -(τ⁻¹ • ((flowAt Z u t z).1 - z.1 - (u - t) • z.2)) := by
            rw [hut']
            simp only [smul_sub, smul_neg, smul_smul, inv_mul_cancel₀ h0, one_smul]
            abel
          rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτp]
          rw [show (u - t) ^ 2 = τ ^ 2 by rw [hτdef]; ring] at hR
          calc τ⁻¹ * ‖(flowAt Z u t z).1 - z.1 - (u - t) • z.2‖ ≤ τ⁻¹ * (Cr * τ ^ 2) :=
                mul_le_mul_of_nonneg_left hR (inv_nonneg.2 hτp.le)
            _ = Cr * τ := by field_simp
            _ ≤ Cr * T := mul_le_mul_of_nonneg_left hτT hCr0
    obtain ⟨k1, k2, k3⟩ := key
    simp only [hG]
    rw [k2, k1]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    exact hmw t z.1 (Ψ z).2 z.2 ((norm_sub_rev _ _).trans_le k3)
  -- antilipschitz
  have hanti : AntilipschitzWith 2 Ψ := by
    by_cases h0 : τ = 0
    · refine AntilipschitzWith.of_le_mul_dist fun z z' => ?_
      rw [show Ψ z = z from if_pos h0, show Ψ z' = z' from if_pos h0, NNReal.coe_ofNat]
      linarith [dist_nonneg (x := z) (y := z')]
    · have hτp : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm h0)
      set R : Phase d → Pos d := fun z => (flowAt Z u t z).1 - z.1 - (u - t) • z.2 with hRdef
      have hRd : ∀ z, HasFDerivAt R ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
          (fderiv ℝ (flowAt Z u t) z) - ContinuousLinearMap.fst ℝ (Pos d) (Pos d) -
          (u - t) • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) z := fun z =>
        (((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp z (hD u t z)).sub
          (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt).sub
          ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.const_smul (u - t))
      have hRl : ∀ z z', ‖R z - R z'‖ ≤ Cr * τ ^ 2 * ‖z - z'‖ := by
        intro z z'
        have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := R)
          (s := univ) (fun x _ => (hRd x).hasFDerivWithinAt)
          (fun x _ => by
            have h := (hCr u hu t ht x).1
            rwa [show (u - t) ^ 2 = τ ^ 2 by rw [hτdef]; ring] at h)
          convex_univ (mem_univ z') (mem_univ z)
        exact this
      have hΨe : ∀ z, Ψ z = z - ((0 : Pos d), τ⁻¹ • R z) := by
        intro z
        rw [show Ψ z = (z.1, τ⁻¹ • (z.1 - (flowAt Z u t z).1)) from if_neg h0]
        have hut' : (u - t) • z.2 = -(τ • z.2) := by rw [hτdef, ← neg_smul, neg_sub]
        refine Prod.ext ?_ ?_
        · simp
        · show τ⁻¹ • (z.1 - (flowAt Z u t z).1) =
            z.2 - τ⁻¹ • ((flowAt Z u t z).1 - z.1 - (u - t) • z.2)
          rw [hut']
          simp only [smul_sub, smul_neg, smul_smul, inv_mul_cancel₀ h0, one_smul]
          abel
      have hsmall : Cr * τ ≤ 1 / 2 := by
        have : τ ≤ 1 / (2 * (Cr + 1)) := hτ₀
        rw [le_div_iff₀ (by positivity)] at this
        nlinarith
      refine AntilipschitzWith.of_le_mul_dist fun z z' => ?_
      rw [dist_eq_norm, dist_eq_norm, hΨe, hΨe, NNReal.coe_ofNat]
      have e : z - ((0 : Pos d), τ⁻¹ • R z) - (z' - ((0 : Pos d), τ⁻¹ • R z')) =
          (z - z') - ((0 : Pos d), τ⁻¹ • (R z - R z')) := by
        ext <;> simp [smul_sub] <;> abel
      rw [e]
      have h1 : ‖(((0 : Pos d), τ⁻¹ • (R z - R z')) : Phase d)‖ ≤ 1 / 2 * ‖z - z'‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos hτp]
        calc τ⁻¹ * ‖R z - R z'‖ ≤ τ⁻¹ * (Cr * τ ^ 2 * ‖z - z'‖) :=
              mul_le_mul_of_nonneg_left (hRl z z') (inv_nonneg.2 hτp.le)
          _ = Cr * τ * ‖z - z'‖ := by field_simp
          _ ≤ 1 / 2 * ‖z - z'‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
      have h2 := norm_sub_norm_le (z - z') (((0 : Pos d), τ⁻¹ • (R z - R z')) : Phase d)
      linarith
  have hΨm : Measurable Ψ := by
    by_cases h0 : τ = 0
    · have : Ψ = id := funext fun z => if_pos h0
      rw [this]; exact measurable_id
    · have : Ψ = fun z => (z.1, τ⁻¹ • (z.1 - (flowAt Z u t z).1)) :=
        funext fun z => if_neg h0
      rw [this]
      have hc2 : Continuous fun z : Phase d => (z.1, τ⁻¹ • (z.1 - (flowAt Z u t z).1)) := by
        fun_prop
      exact hc2.measurable
  refine (lintegral_mono hdom).trans ((hA hanti hΨm hGm).trans ?_)
  refine (mul_le_mul' le_rfl (hCg y y' τ r hτ0 hτT hr0 hr1)).trans (le_of_eq ?_)
  rw [show ((A * 2 : ℝ≥0) : ℝ) ^ (d + d) * Cg * r ^ d * (r + τ) ^ (-α) =
      ((A * 2 : ℝ≥0) : ℝ) ^ (d + d) * (Cg * r ^ d * (r + τ) ^ (-α)) by ring,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((A * 2 : ℝ≥0) : ℝ) ^ (d + d)),
    ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Cg * r ^ d)]

end KineticRiesz.Impl.LaneC.LemFieldderAux
