module

public import KineticRiesz.Impl.LaneC.LemFieldderShiftWeighted

/-!
# Shifted hits, position shift (sec:geometry, eq:pos case, l.2046-2083)

"Changing `x` to `Y(u)` at fixed `v` and using eq:envelope proves the first estimate." The shift
`E` is any measurable map that is `1/4`-Lipschitz in `x` at fixed `v`; the weighted estimate also
needs `v ↦ E` to be `τ/4`-Lipschitz. The conditional consumer supplies both from eq:ED.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- The near-shear remainder `R(z) = X_{u,t}(z) - x - (u-t)v` is `Cr (u-t)²`-Lipschitz. -/
theorem row_lip (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase d,
      ‖((flowAt Z u t z).1 - z.1 - (u - t) • z.2) - ((flowAt Z u t z').1 - z'.1 - (u - t) • z'.2)‖
        ≤ Cr * (u - t) ^ 2 * ‖z - z'‖ := by
  obtain ⟨Cr, hCr0, hCr⟩ := flowAt_row hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hD, -, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨Cr, hCr0, fun u hu t ht z z' => ?_⟩
  set R : Phase d → Pos d := fun z => (flowAt Z u t z).1 - z.1 - (u - t) • z.2 with hRdef
  have hRd : ∀ z, HasFDerivAt R ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      (fderiv ℝ (flowAt Z u t) z) - ContinuousLinearMap.fst ℝ (Pos d) (Pos d) -
      (u - t) • ContinuousLinearMap.snd ℝ (Pos d) (Pos d)) z := fun z =>
    (((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp z (hD u t z)).sub
      (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt).sub
      ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.const_smul (u - t))
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := R)
    (s := univ) (fun x _ => (hRd x).hasFDerivWithinAt)
    (fun x _ => (hCr u hu t ht x).1) convex_univ (mem_univ z') (mem_univ z)

/-- First-hit bound for the position-shifted flow `X_{u,t}(z) + E(z)`, `0 ≤ t-u ≤ τ₀`. -/
theorem hit_first_posShift (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, u ≤ t →
      t - u ≤ τ₀ → ∀ (c : Pos d) (r : ℝ), ∀ E : Phase d → Pos d, Measurable E →
      (∀ v x x', ‖E (x, v) - E (x', v)‖ ≤ 1 / 4 * ‖x - x'‖) →
      ∫⁻ z, (closedBall c (2 * r)).indicator 1 ((flowAt Z u t z).1 + E z) *
          ENNReal.ofReal (shearWeight w t z) ≤
        C * volume (closedBall (0 : Pos d) (2 * r)) := by
  obtain ⟨Cr, hCr0, hRl⟩ := row_lip hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨-, hc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Cm, Mm, hCm, hMm, hEnv⟩ := KineticRiesz.Impl.LaneB.Vacuum.envelope_L1_Linfty hw
  obtain ⟨m, hmm, hmi, hmb, hmI, hmw⟩ := hEnv 0 le_rfl
  obtain ⟨A, hA⟩ := lintegral_fiber_pos_le d
  refine ⟨1 / (2 * (Cr + 1)), by positivity,
    ((A * 2 : ℝ≥0) : ℝ≥0∞) ^ d * ENNReal.ofReal (Cm * (1 + 0) ^ d),
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ENNReal.ofReal_lt_top,
    fun u hu t ht hut hτ c r E hEm hEl => ?_⟩
  have hXc : Continuous fun z => flowAt Z u t z :=
    hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hsmall : Cr * (u - t) ^ 2 ≤ 1 / 4 := by
    have h1 : t - u ≤ 1 / (2 * (Cr + 1)) := hτ
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ t - u := by linarith
    have h3 : t - u ≤ 1 / 2 := by nlinarith
    have e : (u - t) ^ 2 = (t - u) ^ 2 := by ring
    rw [e]; nlinarith
  set φ : Pos d → Pos d → Pos d := fun v x => (flowAt Z u t (x, v)).1 + E (x, v) with hφ
  have hφa : ∀ v, AntilipschitzWith 2 (φ v) := by
    intro v
    refine AntilipschitzWith.of_le_mul_dist fun x x' => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
    have hR := hRl u hu t ht (x, v) (x', v)
    have hn : ‖((x, v) : Phase d) - (x', v)‖ = ‖x - x'‖ := by
      rw [Prod.norm_def]; simp
    rw [hn] at hR
    simp only at hR
    have e : φ v x - φ v x' = (x - x') + (((flowAt Z u t (x, v)).1 - x - (u - t) • v) -
        ((flowAt Z u t (x', v)).1 - x' - (u - t) • v)) + (E (x, v) - E (x', v)) := by
      simp only [hφ]; abel
    rw [e]
    have h1 := norm_add_le ((x - x') + (((flowAt Z u t (x, v)).1 - x - (u - t) • v) -
        ((flowAt Z u t (x', v)).1 - x' - (u - t) • v))) (E (x, v) - E (x', v))
    have h2 := norm_add_le (x - x') (((flowAt Z u t (x, v)).1 - x - (u - t) • v) -
        ((flowAt Z u t (x', v)).1 - x' - (u - t) • v))
    have h3 := norm_sub_norm_le ((x - x') + (((flowAt Z u t (x, v)).1 - x - (u - t) • v) -
        ((flowAt Z u t (x', v)).1 - x' - (u - t) • v)) + (E (x, v) - E (x', v))) (x - x')
    have h4 : ‖(x - x') + (((flowAt Z u t (x, v)).1 - x - (u - t) • v) -
        ((flowAt Z u t (x', v)).1 - x' - (u - t) • v)) + (E (x, v) - E (x', v)) - (x - x')‖ ≤
        1 / 2 * ‖x - x'‖ := by
      have e2 : (x - x') + (((flowAt Z u t (x, v)).1 - x - (u - t) • v) -
          ((flowAt Z u t (x', v)).1 - x' - (u - t) • v)) + (E (x, v) - E (x', v)) - (x - x') =
          (((flowAt Z u t (x, v)).1 - x - (u - t) • v) -
          ((flowAt Z u t (x', v)).1 - x' - (u - t) • v)) + (E (x, v) - E (x', v)) := by abel
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      have := hEl v x x'
      have hx0 := norm_nonneg (x - x')
      nlinarith
    have h5 := norm_sub_norm_le (x - x') ((x - x') + (((flowAt Z u t (x, v)).1 - x - (u - t) • v) -
        ((flowAt Z u t (x', v)).1 - x' - (u - t) • v)) + (E (x, v) - E (x', v)))
    rw [norm_sub_rev (x - x') ((x - x') + (((flowAt Z u t (x, v)).1 - x - (u - t) • v) -
        ((flowAt Z u t (x', v)).1 - x' - (u - t) • v)) + (E (x, v) - E (x', v)))] at h5
    linarith
  have hφm : Measurable fun z : Phase d => φ z.2 z.1 := by
    have : (fun z : Phase d => φ z.2 z.1) = fun z => (flowAt Z u t z).1 + E z := by
      funext z; rfl
    rw [this]
    exact (continuous_fst.comp hXc).measurable.add hEm
  set G : Phase d → ℝ≥0∞ := fun p =>
    (closedBall c (2 * r)).indicator 1 p.1 * ENNReal.ofReal (m p.2) with hG
  have hGm : Measurable G :=
    ((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp (hmm.comp measurable_snd))
  have hle : ∀ z : Phase d, (closedBall c (2 * r)).indicator 1 ((flowAt Z u t z).1 + E z) *
      ENNReal.ofReal (shearWeight w t z) ≤ G (φ z.2 z.1, z.2) := by
    intro z
    have hw' : shearWeight w t (z.1, z.2) ≤ m z.2 := hmw t z.1 z.2 z.2 (by simp)
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hw')
  refine (lintegral_mono hle).trans ((hA hφa hφm hGm).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have hprod : ∫⁻ p, G p = volume (closedBall c (2 * r)) * ∫⁻ v, ENNReal.ofReal (m v) := by
    rw [Measure.volume_eq_prod, show (fun p => G p) = fun p : Pos d × Pos d =>
      (closedBall c (2 * r)).indicator 1 p.1 * ENNReal.ofReal (m p.2) from rfl,
      lintegral_prod_mul (f := (closedBall c (2 * r)).indicator 1)
        (g := fun v => ENNReal.ofReal (m v))
        ((measurable_const.indicator measurableSet_closedBall).aemeasurable)
        ((ENNReal.measurable_ofReal.comp hmm).aemeasurable),
      lintegral_indicator_one measurableSet_closedBall]
  have hmI' : ∫⁻ v, ENNReal.ofReal (m v) ≤ ENNReal.ofReal (Cm * (1 + 0) ^ d) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hmi (Eventually.of_forall fun v => (hmb v).1)]
    exact ENNReal.ofReal_le_ofReal hmI
  rw [hprod, Measure.addHaar_closedBall_center, mul_comm]
  exact mul_le_mul' hmI' le_rfl

/-- Volume of the preimage of a closed ball under a 2-antilipschitz self-map of `Pos d`. -/
theorem vol_preimage_closedBall (d : ℕ) : ∃ V0 : ℝ, 0 ≤ V0 ∧ ∀ {φ : Pos d → Pos d},
    AntilipschitzWith 2 φ → ∀ (c : Pos d) (R : ℝ), 0 ≤ R →
      volume (φ ⁻¹' closedBall c R) ≤ ENNReal.ofReal (V0 * R ^ d) := by
  obtain ⟨A, hA⟩ := pos_volume_preimage_le_of_antilipschitz d
  set vB := (volume (ball (0 : Pos d) 1)).toReal with hvB
  have hvBt : volume (ball (0 : Pos d) 1) < ⊤ := measure_ball_lt_top
  refine ⟨((A * 2 : ℝ≥0) : ℝ) ^ d * vB, by positivity, fun {φ} hφ c R hR => ?_⟩
  refine (hA hφ _).trans (le_of_eq ?_)
  rw [Measure.addHaar_closedBall _ _ hR, finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_toReal hvBt.ne, ← hvB, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- `∫_A (1 + |x-y'|^{-α}) ≤ (2V + I) ρ^{d-α}` when `vol A ≤ V ρ^d`, `0 < ρ ≤ 1`. -/
theorem set_g_bound {α : ℝ} (hα0 : 0 ≤ α) (hαd : α < d) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (y' : Pos d) (A : Set (Pos d)) (ρ V : ℝ), 0 < ρ → ρ ≤ 1 → 0 ≤ V →
      volume A ≤ ENNReal.ofReal (V * ρ ^ d) →
      ∫⁻ x in A, ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) ≤
        ENNReal.ofReal ((2 * V + Cs) * ρ ^ d * ρ ^ (-α)) := by
  have hd1 : 1 ≤ d := by
    have : (0 : ℝ) < d := lt_of_le_of_lt hα0 hαd
    exact_mod_cast this
  have hI := KineticRiesz.Impl.LaneC.PairFlow.lintegral_ball_rpow_lt_top (d := d) hd1 hαd
  set I := (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-α))).toReal with hIdef
  refine ⟨I, ENNReal.toReal_nonneg, fun y' A ρ V hρ hρ1 hV hA => ?_⟩
  have hρa : 1 ≤ ρ ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have hpt : ∀ x, ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) ≤ ENNReal.ofReal (1 + ρ ^ (-α)) +
      (ball y' ρ).indicator (fun x => ENNReal.ofReal (‖x - y'‖ ^ (-α))) x := by
    intro x
    by_cases hx : x ∈ ball y' ρ
    · rw [indicator_of_mem hx, ENNReal.ofReal_add zero_le_one (by positivity),
        ENNReal.ofReal_add zero_le_one (by positivity), add_assoc]
      exact add_le_add le_rfl le_add_self
    · rw [indicator_of_notMem hx, add_zero]
      refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
      have h1 : ρ ≤ ‖x - y'‖ := by
        rw [mem_ball, dist_eq_norm, not_lt] at hx; exact hx
      exact Real.rpow_le_rpow_of_nonpos hρ h1 (by linarith)
  have hm : Measurable fun x : Pos d =>
      (ball y' ρ).indicator (fun x => ENNReal.ofReal (‖x - y'‖ ^ (-α))) x :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.sub_const _).norm.pow_const _)).indicator
      measurableSet_ball
  refine (lintegral_mono (μ := volume.restrict A) fun x => hpt x).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const]
  have h2 : ∫⁻ x in A, (ball y' ρ).indicator (fun x => ENNReal.ofReal (‖x - y'‖ ^ (-α))) x ≤
      ENNReal.ofReal (ρ ^ (d : ℝ)) * ENNReal.ofReal (ρ ^ (-α)) * ENNReal.ofReal I := by
    refine (setLIntegral_le_lintegral A _).trans (le_of_eq ?_)
    rw [lintegral_indicator measurableSet_ball, lintegral_ball_rpow_center α y' hρ,
      hIdef, ENNReal.ofReal_toReal hI.ne]
  refine (add_le_add (mul_le_mul' le_rfl hA) h2).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_natCast]
  have hρd : 0 ≤ ρ ^ d := by positivity
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  have hVd : 0 ≤ V * ρ ^ d := by positivity
  have h3 := mul_le_mul_of_nonneg_right hρa hVd
  have e : (2 * V + I) * ρ ^ d * ρ ^ (-α) =
      ρ ^ (-α) * (V * ρ ^ d) + ρ ^ (-α) * (V * ρ ^ d) + ρ ^ d * ρ ^ (-α) * I := by ring
  rw [e]
  nlinarith

/-- `x`-fiber antilipschitz bound for `x ↦ X(x,v) + E(x,v)`. -/
theorem fiber_x_anti {X E : Phase d → Pos d} {σ L : ℝ}
    (hR : ∀ z z' : Phase d, ‖(X z - z.1 - σ • z.2) - (X z' - z'.1 - σ • z'.2)‖ ≤ L * ‖z - z'‖)
    (hL : L ≤ 1 / 4) (hE : ∀ v x x', ‖E (x, v) - E (x', v)‖ ≤ 1 / 4 * ‖x - x'‖) (v : Pos d) :
    AntilipschitzWith 2 (fun x => X (x, v) + E (x, v)) := by
  refine AntilipschitzWith.of_le_mul_dist fun x x' => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  have h1 := hR (x, v) (x', v)
  have hn : ‖((x, v) : Phase d) - (x', v)‖ = ‖x - x'‖ := by rw [Prod.norm_def]; simp
  rw [hn] at h1
  simp only at h1
  set D := (X (x, v) - x - σ • v) - (X (x', v) - x' - σ • v) with hD
  have e : X (x, v) + E (x, v) - (X (x', v) + E (x', v)) = (x - x') + (D + (E (x, v) - E (x', v))) := by
    rw [hD]; abel
  rw [e]
  have h2 : ‖D + (E (x, v) - E (x', v))‖ ≤ 1 / 2 * ‖x - x'‖ := by
    refine (norm_add_le _ _).trans ?_
    have := hE v x x'
    have hx0 := norm_nonneg (x - x')
    nlinarith
  have h3 := norm_sub_norm_le (x - x') (-(D + (E (x, v) - E (x', v))))
  rw [sub_neg_eq_add, norm_neg] at h3
  linarith

/-- `v`-fiber antilipschitz bound for `v ↦ -τ⁻¹ (X(x,v) + E(x,v))`, with `σ = -τ`. -/
theorem fiber_v_anti {X E : Phase d → Pos d} {τ L : ℝ} (hτ : 0 < τ)
    (hR : ∀ z z' : Phase d, ‖(X z - z.1 - (-τ) • z.2) - (X z' - z'.1 - (-τ) • z'.2)‖ ≤ L * ‖z - z'‖)
    (hL : L ≤ τ / 4) (hE : ∀ x a b, ‖E (x, a) - E (x, b)‖ ≤ τ / 4 * ‖a - b‖) (x : Pos d) :
    AntilipschitzWith 2 (fun v => -τ⁻¹ • (X (x, v) + E (x, v))) := by
  refine AntilipschitzWith.of_le_mul_dist fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  have h1 := hR (x, a) (x, b)
  have hn : ‖((x, a) : Phase d) - (x, b)‖ = ‖a - b‖ := by rw [Prod.norm_def]; simp
  rw [hn] at h1
  simp only at h1
  set D := (X (x, a) - x - (-τ) • a) - (X (x, b) - x - (-τ) • b) with hD
  have e : -τ⁻¹ • (X (x, a) + E (x, a)) - -τ⁻¹ • (X (x, b) + E (x, b)) =
      (a - b) - τ⁻¹ • (D + (E (x, a) - E (x, b))) := by
    rw [hD]
    simp only [neg_smul, smul_add, smul_sub, smul_neg, smul_smul, neg_mul, mul_neg,
      inv_mul_cancel₀ hτ.ne', one_smul, neg_neg]
    abel
  rw [e]
  have h2 : ‖τ⁻¹ • (D + (E (x, a) - E (x, b)))‖ ≤ 1 / 2 * ‖a - b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτ]
    have h4 : ‖D + (E (x, a) - E (x, b))‖ ≤ τ / 2 * ‖a - b‖ := by
      refine (norm_add_le _ _).trans ?_
      have := hE x a b
      have hx0 := norm_nonneg (a - b)
      nlinarith
    calc τ⁻¹ * ‖D + (E (x, a) - E (x, b))‖ ≤ τ⁻¹ * (τ / 2 * ‖a - b‖) :=
          mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hτ.le)
      _ = 1 / 2 * ‖a - b‖ := by field_simp
  have h3 := norm_sub_norm_le (a - b) (τ⁻¹ • (D + (E (x, a) - E (x, b))))
  linarith

/-- Real bookkeeping for `hit_weighted_posShift`, case `τ > r`. -/
theorem posw_arith {ρv τd P Rd V0 Tα X a2 bT C1r vB Mm I A0 : ℝ}
    (hτd : ρv * τd = V0 * P * Rd) (hta : Tα ≤ a2 * X) (hone : 1 ≤ bT * X) (hC1r0 : 0 ≤ C1r)
    (hvB0 : 0 ≤ vB) (hMm : 0 ≤ Mm) (hI0 : 0 ≤ I) (hV0 : 0 ≤ V0) (hP : 0 ≤ P) (hRd : 0 ≤ Rd)
    (hX : 0 ≤ X) (ha2 : 0 ≤ a2) (hbT : 0 ≤ bT) (hA0 : 0 ≤ A0) (hTα : 0 ≤ Tα) (hτd0 : 0 ≤ τd) :
    (1 + Tα) * (C1r * (P * vB * Rd)) + Mm * (ρv * (τd * vB + τd * Tα * I)) ≤
      (A0 + (bT + a2) * C1r * (P * vB) + Mm * (V0 * P) * (vB * bT + I * a2)) * Rd * X := by
  have e2 : Mm * (ρv * (τd * vB + τd * Tα * I)) = Mm * (ρv * τd) * (vB + Tα * I) := by ring
  rw [e2, hτd]
  have h1 : (1 + Tα) * (C1r * (P * vB * Rd)) ≤ (bT + a2) * X * (C1r * (P * vB * Rd)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : Mm * (V0 * P * Rd) * (vB + Tα * I) ≤ Mm * (V0 * P * Rd) * ((vB * bT + I * a2) * X) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hone hvB0
    have := mul_le_mul_of_nonneg_right hta hI0
    nlinarith
  have h0 : 0 ≤ A0 * Rd * X := by positivity
  nlinarith

/-- `∫_{B(y',τ)} (1 + |x-y'|^{-α}) = τ^d vB + τ^d τ^{-α} I`. -/
theorem ball_g_eval (α : ℝ) {vB I : ℝ} (hvB : volume (ball (0 : Pos d) 1) = ENNReal.ofReal vB)
    (hI : ∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-α)) = ENNReal.ofReal I)
    (hvB0 : 0 ≤ vB) (hI0 : 0 ≤ I) (y' : Pos d) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ x in ball y' τ, ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) =
      ENNReal.ofReal (τ ^ d * vB + τ ^ d * τ ^ (-α) * I) := by
  have hsplit : ∀ x, ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) =
      1 + ENNReal.ofReal (‖x - y'‖ ^ (-α)) := fun x => by
    rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one]
  simp_rw [hsplit]
  rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul,
    lintegral_ball_rpow_center α y' hτ, Measure.addHaar_ball_of_pos _ _ hτ,
    finrank_euclideanSpace_fin, hvB, hI, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), Real.rpow_natCast]

/-- Case `τ ≤ r` of the position-shifted eq:weighted, generic in the flow. -/
theorem posw_small {α : ℝ} {X E : Phase d → Pos d} (hXc : Continuous X) (hEm : Measurable E)
    {σ L : ℝ}
    (hR : ∀ z z' : Phase d, ‖(X z - z.1 - σ • z.2) - (X z' - z'.1 - σ • z'.2)‖ ≤ L * ‖z - z'‖)
    (hL : L ≤ 1 / 4) (hEx : ∀ v x x', ‖E (x, v) - E (x', v)‖ ≤ 1 / 4 * ‖x - x'‖)
    {m : Pos d → ℝ} (hmm : Measurable m) {Mi : ℝ}
    (hm1 : ∫⁻ v, ENNReal.ofReal (m v) ≤ ENNReal.ofReal Mi) {W : Phase d → ℝ}
    (hW : ∀ x v, W (x, v) ≤ m v) {V0 : ℝ} (hV0 : 0 ≤ V0)
    (hvol : ∀ {φ : Pos d → Pos d}, AntilipschitzWith 2 φ → ∀ (c : Pos d) (R : ℝ), 0 ≤ R →
      volume (φ ⁻¹' closedBall c R) ≤ ENNReal.ofReal (V0 * R ^ d))
    {Cs : ℝ} (hset : ∀ (y' : Pos d) (A : Set (Pos d)) (ρ V : ℝ), 0 < ρ → ρ ≤ 1 → 0 ≤ V →
      volume A ≤ ENNReal.ofReal (V * ρ ^ d) →
      ∫⁻ x in A, ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) ≤
        ENNReal.ofReal ((2 * V + Cs) * ρ ^ d * ρ ^ (-α)))
    (c y' : Pos d) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ z, (closedBall c (2 * r)).indicator 1 (X z + E z) *
        ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α)) * ENNReal.ofReal (W z) ≤
      ENNReal.ofReal Mi * ENNReal.ofReal ((2 * (V0 * 2 ^ d) + Cs) * r ^ d * r ^ (-α)) := by
  set B := closedBall c (2 * r) with hB
  set g : Pos d → ℝ≥0∞ := fun x => ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) with hg
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (measurable_const.add
      ((measurable_id.sub_const _).norm.pow_const _))
  have hHm : Measurable fun z : Phase d => X z + E z := hXc.measurable.add hEm
  set S : Set (Phase d) := (fun z => X z + E z) ⁻¹' B with hS
  have hSm : MeasurableSet S := hHm measurableSet_closedBall
  have hpt : ∀ z : Phase d, B.indicator 1 (X z + E z) * g z.1 * ENNReal.ofReal (W z) ≤
      S.indicator (fun z => ENNReal.ofReal (m z.2) * g z.1) z := by
    intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, indicator_of_mem (show _ ∈ B from hz), Pi.one_apply, one_mul,
        mul_comm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hW z.1 z.2)) le_rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem (show _ ∉ B from hz), zero_mul, zero_mul]
  refine (lintegral_mono hpt).trans ?_
  have hFm : Measurable (S.indicator fun z : Phase d => ENNReal.ofReal (m z.2) * g z.1) :=
    ((hmm.ennreal_ofReal.comp measurable_snd).mul (hgm.comp measurable_fst)).indicator hSm
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hFm.aemeasurable]
  set K1 := (2 * (V0 * 2 ^ d) + Cs) * r ^ d * r ^ (-α) with hK1
  have hinner : ∀ v, ∫⁻ x, S.indicator (fun z : Phase d => ENNReal.ofReal (m z.2) * g z.1) (x, v)
      ≤ ENNReal.ofReal K1 * ENNReal.ofReal (m v) := by
    intro v
    set Av := (fun x => X (x, v) + E (x, v)) ⁻¹' B with hAv
    have hAvm : MeasurableSet Av :=
      ((hXc.comp (continuous_id.prodMk continuous_const)).measurable.add
        (hEm.comp (measurable_id.prodMk measurable_const))) measurableSet_closedBall
    have e : ∀ x, S.indicator (fun z : Phase d => ENNReal.ofReal (m z.2) * g z.1) (x, v) =
        ENNReal.ofReal (m v) * Av.indicator g x := by
      intro x
      by_cases hx : x ∈ Av
      · rw [indicator_of_mem (show (x, v) ∈ S from hx), indicator_of_mem hx]
      · rw [indicator_of_notMem (show (x, v) ∉ S from hx), indicator_of_notMem hx, mul_zero]
    simp_rw [e]
    rw [lintegral_const_mul _ (hgm.indicator hAvm), lintegral_indicator hAvm, mul_comm]
    refine mul_le_mul' ?_ le_rfl
    have hva : volume Av ≤ ENNReal.ofReal ((V0 * 2 ^ d) * r ^ d) := by
      refine (hvol (fiber_x_anti hR hL hEx v) c (2 * r) (by positivity)).trans (le_of_eq ?_)
      rw [mul_pow]; ring_nf
    exact hset y' Av r (V0 * 2 ^ d) hr0 hr1 (by positivity) hva
  refine (lintegral_mono hinner).trans ?_
  rw [lintegral_const_mul _ hmm.ennreal_ofReal, mul_comm]
  exact mul_le_mul' hm1 le_rfl

/-- The near part of case `τ > r`: `v`-fiber change at fixed `x`. -/
theorem posw_near {α : ℝ} {X E : Phase d → Pos d} (hXc : Continuous X) (hEm : Measurable E)
    {τ L : ℝ} (hτ : 0 < τ)
    (hR : ∀ z z' : Phase d, ‖(X z - z.1 - (-τ) • z.2) - (X z' - z'.1 - (-τ) • z'.2)‖ ≤ L * ‖z - z'‖)
    (hL : L ≤ τ / 4) (hEv : ∀ x a b, ‖E (x, a) - E (x, b)‖ ≤ τ / 4 * ‖a - b‖) {V0 : ℝ}
    (hvol : ∀ {φ : Pos d → Pos d}, AntilipschitzWith 2 φ → ∀ (c : Pos d) (R : ℝ), 0 ≤ R →
      volume (φ ⁻¹' closedBall c R) ≤ ENNReal.ofReal (V0 * R ^ d))
    (c y' : Pos d) {r : ℝ} (hr0 : 0 < r) :
    ∫⁻ z, (ball y' τ).indicator (fun x => ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α))) z.1 *
        (closedBall c (2 * r)).indicator 1 (X z + E z) ≤
      ENNReal.ofReal (V0 * (τ⁻¹ * (2 * r)) ^ d) *
        ∫⁻ x in ball y' τ, ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) := by
  set B := closedBall c (2 * r) with hB
  set g : Pos d → ℝ≥0∞ := fun x => ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) with hg
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (measurable_const.add
      ((measurable_id.sub_const _).norm.pow_const _))
  have hHm : Measurable fun z : Phase d => X z + E z := hXc.measurable.add hEm
  have hBi : Measurable fun z : Phase d => B.indicator (1 : Pos d → ℝ≥0∞) (X z + E z) :=
    (measurable_const.indicator measurableSet_closedBall).comp hHm
  have hH2m : Measurable fun z : Phase d => (ball y' τ).indicator g z.1 * B.indicator 1 (X z + E z) :=
    ((hgm.indicator measurableSet_ball).comp measurable_fst).mul hBi
  set ρv : ℝ := V0 * (τ⁻¹ * (2 * r)) ^ d with hρv
  have hinner : ∀ x, ∫⁻ v, (ball y' τ).indicator g x * B.indicator 1 (X (x, v) + E (x, v)) ≤
      (ball y' τ).indicator g x * ENNReal.ofReal ρv := by
    intro x
    have hφm : Measurable fun v => X (x, v) + E (x, v) :=
      (hXc.comp (continuous_const.prodMk continuous_id)).measurable.add
        (hEm.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_const_mul (f := fun v => B.indicator (1 : Pos d → ℝ≥0∞) (X (x, v) + E (x, v)))
      _ ((measurable_const.indicator measurableSet_closedBall).comp hφm)]
    refine mul_le_mul' le_rfl ?_
    set ψ : Pos d → Pos d := fun v => -τ⁻¹ • (X (x, v) + E (x, v)) with hψ
    have hψm : Measurable ψ := by
      have := hφm.const_smul (-τ⁻¹)
      exact this
    have e : (fun v => B.indicator (1 : Pos d → ℝ≥0∞) (X (x, v) + E (x, v))) =
        (ψ ⁻¹' closedBall (-τ⁻¹ • c) (τ⁻¹ * (2 * r))).indicator 1 := by
      funext v
      have hmem : (X (x, v) + E (x, v)) ∈ B ↔ ψ v ∈ closedBall (-τ⁻¹ • c) (τ⁻¹ * (2 * r)) := by
        simp only [hψ, hB, mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, norm_neg,
          Real.norm_eq_abs, abs_inv, abs_of_pos hτ]
        constructor
        · intro h; exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 hτ.le)
        · intro h
          have := mul_le_mul_of_nonneg_left h hτ.le
          rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul, one_mul] at this
      by_cases hv : (X (x, v) + E (x, v)) ∈ B
      · rw [indicator_of_mem hv, indicator_of_mem (show v ∈ _ from hmem.1 hv)]; rfl
      · rw [indicator_of_notMem hv, indicator_of_notMem (show v ∉ _ from fun h => hv (hmem.2 h))]
    rw [e, lintegral_indicator_one (hψm measurableSet_closedBall)]
    exact hvol (fiber_v_anti hτ hR hL hEv x) _ _ (by positivity)
  rw [Measure.volume_eq_prod, lintegral_prod _ hH2m.aemeasurable]
  refine (lintegral_mono hinner).trans ?_
  rw [lintegral_mul_const _ (hgm.indicator measurableSet_ball), mul_comm,
    lintegral_indicator measurableSet_ball]

/-- **eq:weighted** for the position-shifted flow `X_{u,t}(z) + E(z)` (l.2073-2083). -/
theorem hit_weighted_posShift (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {α : ℝ} (hα0 : 0 ≤ α)
    (hαd : α < d) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, u ≤ t →
      t - u ≤ τ₀ → ∀ (c y' : Pos d) (r : ℝ), 0 < r → r ≤ 1 →
      ∀ E : Phase d → Pos d, Measurable E →
      (∀ v x x', ‖E (x, v) - E (x', v)‖ ≤ 1 / 4 * ‖x - x'‖) →
      (∀ x a b, ‖E (x, a) - E (x, b)‖ ≤ (t - u) / 4 * ‖a - b‖) →
      ∫⁻ z, (closedBall c (2 * r)).indicator 1 ((flowAt Z u t z).1 + E z) *
          ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α)) * ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal (C * r ^ d * (r + (t - u)) ^ (-α)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨Cr, hCr0, hRl⟩ := row_lip hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨-, hc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Cm, Mm, hCm, hMm, hEnv⟩ := KineticRiesz.Impl.LaneB.Vacuum.envelope_L1_Linfty hw
  obtain ⟨m, hmm, hmi, hmb, hmI, hmw⟩ := hEnv 0 le_rfl
  obtain ⟨τ₁, hτ₁, C₁, hC₁, hfirst⟩ := hit_first_posShift hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨V0, hV0, hvol⟩ := vol_preimage_closedBall d
  obtain ⟨Cs, hCs, hset⟩ := set_g_bound (d := d) hα0 hαd
  have hI := KineticRiesz.Impl.LaneC.PairFlow.lintegral_ball_rpow_lt_top (d := d) hd1 hαd
  set I := (∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-α))).toReal with hIdef
  set vB := (volume (ball (0 : Pos d) 1)).toReal with hvB
  have hvBt : volume (ball (0 : Pos d) 1) < ⊤ := measure_ball_lt_top
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  have hvB0 : 0 ≤ vB := ENNReal.toReal_nonneg
  set C1r := C₁.toReal with hC1r
  have hC1r0 : 0 ≤ C1r := ENNReal.toReal_nonneg
  set a2 : ℝ := 2 ^ α with ha2
  set bT : ℝ := (1 + (T : ℝ)) ^ α with hbT
  have hm1 : ∫⁻ v, ENNReal.ofReal (m v) ≤ ENNReal.ofReal (Cm * (1 + 0) ^ d) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hmi (Eventually.of_forall fun v => (hmb v).1)]
    exact ENNReal.ofReal_le_ofReal hmI
  refine ⟨min τ₁ (1 / (4 * (Cr + 1))), lt_min hτ₁ (by positivity),
    Cm * (1 + 0) ^ d * (2 * (V0 * 2 ^ d) + Cs) * a2 + (bT + a2) * C1r * (2 ^ d * vB) +
      Mm * (V0 * 2 ^ d) * (vB * bT + I * a2), by positivity,
    fun u hu t ht hut hτ c y' r hr0 hr1 E hEm hEx hEv => ?_⟩
  set τ := t - u with hτdef
  have hτ0 : 0 ≤ τ := by linarith
  have hτ1 : τ ≤ τ₁ := hτ.trans (min_le_left _ _)
  have hτC : Cr * τ ≤ 1 / 4 ∧ τ ≤ 1 / 4 := by
    have h1 : τ ≤ 1 / (4 * (Cr + 1)) := hτ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    constructor <;> nlinarith [mul_nonneg hCr0 hτ0]
  have hL : Cr * (u - t) ^ 2 ≤ τ / 4 := by
    rw [show (u - t) ^ 2 = τ * τ by rw [hτdef]; ring]
    nlinarith [hτC.1]
  have hL' : Cr * (u - t) ^ 2 ≤ 1 / 4 := hL.trans (by linarith [hτC.2])
  have hRu : ∀ z z' : Phase d, ‖((flowAt Z u t z).1 - z.1 - (u - t) • z.2) -
      ((flowAt Z u t z').1 - z'.1 - (u - t) • z'.2)‖ ≤ Cr * (u - t) ^ 2 * ‖z - z'‖ :=
    hRl u hu t ht
  have hXc : Continuous fun z => (flowAt Z u t z).1 :=
    continuous_fst.comp (hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hrτ : 0 < r + τ := by positivity
  have hτa : ∀ ρ : ℝ, 0 < ρ → r ≤ ρ → τ ≤ ρ → ρ ^ (-α) ≤ a2 * (r + τ) ^ (-α) := by
    intro ρ hρ h1 h2
    have : (2 * ρ) ^ (-α) ≤ (r + τ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hrτ (by linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num) hρ.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at this
    have h2p : (0 : ℝ) < 2 ^ α := by positivity
    calc ρ ^ (-α) = 2 ^ α * ((2 ^ α)⁻¹ * ρ ^ (-α)) := by field_simp
      _ ≤ a2 * (r + τ) ^ (-α) := mul_le_mul_of_nonneg_left this h2p.le
  have hone : 1 ≤ bT * (r + τ) ^ (-α) := by
    have hτT : τ ≤ T := by linarith [ht.2, hu.1]
    have : (1 + (T : ℝ)) ^ (-α) ≤ (r + τ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hrτ (by linarith) (by linarith)
    calc (1 : ℝ) = bT * (1 + (T : ℝ)) ^ (-α) := by
          rw [hbT, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      _ ≤ bT * (r + τ) ^ (-α) := mul_le_mul_of_nonneg_left this (by positivity)
  have hvB' : volume (ball (0 : Pos d) 1) = ENNReal.ofReal vB := by
    rw [hvB, ENNReal.ofReal_toReal hvBt.ne]
  have hI' : ∫⁻ W in ball (0 : Pos d) 1, ENNReal.ofReal (‖W‖ ^ (-α)) = ENNReal.ofReal I := by
    rw [hIdef, ENNReal.ofReal_toReal hI.ne]
  rcases le_or_gt τ r with hτr | hτr
  · ---------------- case `τ ≤ r`
    refine (posw_small (X := fun z => (flowAt Z u t z).1) hXc hEm hRu hL' hEx hmm hm1
      (W := shearWeight w t) (fun x v => hmw t x v v (by simp)) hV0 hvol hset c y' hr0 hr1).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hra := hτa r hr0 le_rfl hτr
    set X := (r + τ) ^ (-α) with hX
    have hK1' : (2 * (V0 * 2 ^ d) + Cs) * r ^ d * r ^ (-α) ≤
        (2 * (V0 * 2 ^ d) + Cs) * (r ^ d * (a2 * X)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hra (by positivity))
        (by positivity)
    have hX0 : 0 ≤ (bT + a2) * C1r * (2 ^ d * vB) * (r ^ d * X) +
        Mm * (V0 * 2 ^ d) * (vB * bT + I * a2) * (r ^ d * X) := by positivity
    have hCm1 : 0 ≤ Cm * (1 + 0) ^ d := by positivity
    have e3 : (Cm * (1 + 0) ^ d * (2 * (V0 * 2 ^ d) + Cs) * a2 + (bT + a2) * C1r * (2 ^ d * vB) +
        Mm * (V0 * 2 ^ d) * (vB * bT + I * a2)) * r ^ d * X =
        Cm * (1 + 0) ^ d * ((2 * (V0 * 2 ^ d) + Cs) * (r ^ d * (a2 * X))) +
        ((bT + a2) * C1r * (2 ^ d * vB) * (r ^ d * X) +
        Mm * (V0 * 2 ^ d) * (vB * bT + I * a2) * (r ^ d * X)) := by ring
    rw [e3]
    have := mul_le_mul_of_nonneg_left hK1' hCm1
    linarith
  · ---------------- case `τ > r`
    have hτp : 0 < τ := lt_trans hr0 hτr
    set B := closedBall c (2 * r) with hB
    set g : Pos d → ℝ≥0∞ := fun x => ENNReal.ofReal (1 + ‖x - y'‖ ^ (-α)) with hg
    have hgm : Measurable g := ENNReal.measurable_ofReal.comp (measurable_const.add
      ((measurable_id.sub_const _).norm.pow_const _))
    have hHm : Measurable fun z : Phase d => (flowAt Z u t z).1 + E z := hXc.measurable.add hEm
    have hωm : Measurable fun z : Phase d => ENNReal.ofReal (shearWeight w t z) := by
      unfold shearWeight
      exact ENNReal.measurable_ofReal.comp (hw.2.1.continuous.measurable.comp (by fun_prop))
    have hBi : Measurable fun z : Phase d => B.indicator (1 : Pos d → ℝ≥0∞)
        ((flowAt Z u t z).1 + E z) :=
      (measurable_const.indicator measurableSet_closedBall).comp hHm
    set H1 : Phase d → ℝ≥0∞ := fun z => B.indicator 1 ((flowAt Z u t z).1 + E z) *
      ENNReal.ofReal (shearWeight w t z) with hH1
    set H2 : Phase d → ℝ≥0∞ := fun z => (ball y' τ).indicator g z.1 *
        B.indicator 1 ((flowAt Z u t z).1 + E z) with hH2
    have hH1m : Measurable H1 := hBi.mul hωm
    have hH2m : Measurable H2 := ((hgm.indicator measurableSet_ball).comp measurable_fst).mul hBi
    have hpt : ∀ z : Phase d, B.indicator 1 ((flowAt Z u t z).1 + E z) * g z.1 *
        ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal (1 + τ ^ (-α)) * H1 z + ENNReal.ofReal Mm * H2 z := by
      intro z
      have hωM : shearWeight w t z ≤ Mm := (hmw t z.1 z.2 z.2 (by simp)).trans (hmb z.2).2
      by_cases hx : z.1 ∈ ball y' τ
      · refine le_add_left ?_
        simp only [hH2, indicator_of_mem hx]
        calc B.indicator 1 ((flowAt Z u t z).1 + E z) * g z.1 * ENNReal.ofReal (shearWeight w t z)
            ≤ B.indicator 1 ((flowAt Z u t z).1 + E z) * g z.1 * ENNReal.ofReal Mm :=
              mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hωM)
          _ = _ := by ring
      · refine le_add_right ?_
        have hgz : g z.1 ≤ ENNReal.ofReal (1 + τ ^ (-α)) := by
          refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
          have h1 : τ ≤ ‖z.1 - y'‖ := by
            rw [mem_ball, dist_eq_norm, not_lt] at hx; exact hx
          exact Real.rpow_le_rpow_of_nonpos hτp h1 (by linarith)
        simp only [hH1]
        calc B.indicator 1 ((flowAt Z u t z).1 + E z) * g z.1 * ENNReal.ofReal (shearWeight w t z)
            ≤ B.indicator 1 ((flowAt Z u t z).1 + E z) * ENNReal.ofReal (1 + τ ^ (-α)) *
              ENNReal.ofReal (shearWeight w t z) := mul_le_mul' (mul_le_mul' le_rfl hgz) le_rfl
          _ = _ := by ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (hH1m.const_mul _), lintegral_const_mul _ hH1m,
      lintegral_const_mul _ hH2m]
    have h1 : ∫⁻ z, H1 z ≤ ENNReal.ofReal (C1r * (2 ^ d * vB * r ^ d)) := by
      refine (hfirst u hu t ht hut hτ1 c r E hEm hEx).trans (le_of_eq ?_)
      rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin, hvB',
        ← ENNReal.ofReal_mul (by positivity),
        show C₁ = ENNReal.ofReal C1r from (ENNReal.ofReal_toReal hC₁.ne).symm,
        ← ENNReal.ofReal_mul hC1r0]
      congr 2
      rw [mul_pow]; ring
    have hRv : ∀ z z' : Phase d, ‖((flowAt Z u t z).1 - z.1 - (-τ) • z.2) -
        ((flowAt Z u t z').1 - z'.1 - (-τ) • z'.2)‖ ≤ Cr * (u - t) ^ 2 * ‖z - z'‖ := by
      intro z z'
      have := hRu z z'
      rw [show u - t = -τ by rw [hτdef]; ring] at this ⊢
      exact this
    have h2 : ∫⁻ z, H2 z ≤ ENNReal.ofReal (V0 * (τ⁻¹ * (2 * r)) ^ d) *
        ENNReal.ofReal (τ ^ d * vB + τ ^ d * τ ^ (-α) * I) := by
      rw [← ball_g_eval α hvB' hI' hvB0 hI0 y' hτp]
      exact posw_near (X := fun z => (flowAt Z u t z).1) hXc hEm hτp hRv hL hEv hvol c y' hr0
    refine (add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl h2)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hτd : V0 * (τ⁻¹ * (2 * r)) ^ d * τ ^ d = V0 * 2 ^ d * r ^ d := by
      rw [mul_assoc, ← mul_pow, show τ⁻¹ * (2 * r) * τ = 2 * r by field_simp, mul_pow]; ring
    exact posw_arith hτd (hτa τ hτp hτr.le le_rfl) hone hC1r0 hvB0 hMm hI0 hV0
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity)

end KineticRiesz.Impl.LaneC.LemFieldderAux
