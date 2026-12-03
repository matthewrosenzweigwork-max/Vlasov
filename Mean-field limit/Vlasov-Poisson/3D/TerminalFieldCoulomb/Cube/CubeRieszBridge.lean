import Mathlib
import TerminalFieldCoulomb.Cube.CubeMultiplierExt

/-!
# `cube_riesz_repr`: the `C¹` bridge (advisory A24, C1)

For `Q ∈ C¹(ℝ³)` with `Q` and `∂_jQ` integrable and bounded, the bounded `L^p` extension `T` of
`g ↦ (∂_jK^ℓ) * g` (`cube_multiplier`) agrees a.e. with `x ↦ ∫ K^ℓ(y) ∂_jQ(x - y) dy`
(`cube_riesz_C1_bridge`).  Ingredients: the integrable-times-bounded convolution bound
(`integrable_Kc_mul_shift`), a fixed smooth cutoff family with `|∇χ_R| ≤ B/R`
(`cutoff`, `exists_fderiv_cutoff_bound`), pointwise convergence of the cut-off convolutions
(`tendsto_dKconv_cutoff`), `L^p` convergence of `Qχ_R → Q` (`tendsto_eLpNorm_cutoff_sub`) and
`L¹ ∩ L^∞ ⊆ L^p` (`memLp_of_integrable_of_bound`).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

/-- `K^w * u` is integrable for `u` integrable and bounded. -/
theorem integrable_Kc_mul_shift (w x : Space) {u : Space → ℝ} (hu : Integrable u) {M : ℝ}
    (hb : ∀ z, |u z| ≤ M) : Integrable (fun y => Kc w y * u (x - y)) := by
  have hu' : Integrable (fun y => u (x - y)) := hu.comp_sub_left x
  have hK : IntegrableOn (fun y => ‖coulombForce y‖) (closedBall (0 : Space) 1) :=
    (locallyIntegrable_coulombForce.integrableOn_isCompact (isCompact_closedBall 0 1)).norm
  have hdom : Integrable (fun y => ‖w‖ * (M * (closedBall (0 : Space) 1).indicator
      (fun y => ‖coulombForce y‖) y + |u (x - y)|)) :=
    (((hK.integrable_indicator measurableSet_closedBall).const_mul M).add hu'.abs).const_mul _
  refine hdom.mono' ((measurable_Kc w).aestronglyMeasurable.mul hu'.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun y => ?_
  have hKy : |Kc w y| ≤ ‖w‖ * ‖coulombForce y‖ := abs_real_inner_le_norm _ _
  have hub : |u (x - y)| ≤ M := hb _
  have hM : 0 ≤ M := (abs_nonneg _).trans hub
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hy : y ∈ closedBall (0 : Space) 1
  · rw [indicator_of_mem hy]
    calc |Kc w y| * |u (x - y)| ≤ (‖w‖ * ‖coulombForce y‖) * M := by gcongr
      _ ≤ _ := by
        have := abs_nonneg (u (x - y))
        nlinarith [norm_nonneg w, norm_nonneg (coulombForce y), mul_nonneg (norm_nonneg w) this]
  · rw [indicator_of_notMem hy]
    have hy1 : 1 ≤ ‖y‖ := by
      by_contra h
      exact hy (by simpa using (not_le.1 h).le)
    have hKl : ‖coulombForce y‖ ≤ 1 := by
      rw [norm_coulombForce]
      have : 1 ≤ ‖y‖ ^ 2 := one_le_pow₀ hy1
      exact inv_le_one_of_one_le₀ this
    calc |Kc w y| * |u (x - y)| ≤ (‖w‖ * 1) * |u (x - y)| := by
          gcongr; exact hKy.trans (by gcongr)
      _ = _ := by ring

/-- A fixed smooth bump equal to `1` on the unit ball with support in the ball of radius `2`. -/
noncomputable def bumpC : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff at scale `R`. -/
noncomputable def cutoff (R : ℝ) (z : Space) : ℝ := bumpC (R⁻¹ • z)

theorem contDiff_cutoff (R : ℝ) : ContDiff ℝ 1 (cutoff R) :=
  (bumpC.contDiff (n := 1)).comp (contDiff_id.const_smul R⁻¹)

theorem hasCompactSupport_cutoff {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoff R) := by
  have h := bumpC.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))
  exact h

theorem cutoff_nonneg (R : ℝ) (z : Space) : 0 ≤ cutoff R z := bumpC.nonneg

theorem cutoff_le_one (R : ℝ) (z : Space) : cutoff R z ≤ 1 := bumpC.le_one

theorem cutoff_eq_one {R : ℝ} (hR : 0 < R) {z : Space} (hz : ‖z‖ ≤ R) : cutoff R z = 1 := by
  apply bumpC.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR]
  show R⁻¹ * ‖z‖ ≤ (1 : ℝ)
  rw [inv_mul_le_iff₀ hR]; linarith

theorem exists_fderiv_cutoff_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 < R → ∀ z v : Space, |fderiv ℝ (cutoff R) z v| ≤ B / R * ‖v‖ := by
  obtain ⟨B, hB⟩ := (bumpC.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((bumpC.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  refine ⟨max B 0, le_max_right _ _, fun R hR z v => ?_⟩
  have hd : HasFDerivAt (cutoff R) ((fderiv ℝ bumpC (R⁻¹ • z)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Space)) z := by
    have h1 : HasFDerivAt (fun z : Space => R⁻¹ • z) (R⁻¹ • ContinuousLinearMap.id ℝ Space) z :=
      (hasFDerivAt_id z).const_smul R⁻¹
    exact ((bumpC.contDiff (n := 1)).differentiable one_ne_zero (R⁻¹ • z)).hasFDerivAt.comp z h1
  rw [hd.fderiv]
  show |fderiv ℝ bumpC (R⁻¹ • z) (R⁻¹ • v)| ≤ _
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hR)]
  have h2 : |fderiv ℝ bumpC (R⁻¹ • z) v| ≤ max B 0 * ‖v‖ := by
    have := (fderiv ℝ bumpC (R⁻¹ • z)).le_opNorm v
    rw [Real.norm_eq_abs] at this
    exact this.trans (by gcongr; exact (hB _).trans (le_max_left _ _))
  calc R⁻¹ * |fderiv ℝ (⇑bumpC) (R⁻¹ • z) v| ≤ R⁻¹ * (max B 0 * ‖v‖) := by gcongr
    _ = max B 0 / R * ‖v‖ := by ring

theorem fderiv_mul_cutoff {Q : Space → ℝ} (hQ : ContDiff ℝ 1 Q) (R : ℝ) (z v : Space) :
    fderiv ℝ (fun y => Q y * cutoff R y) z v =
      Q z * fderiv ℝ (cutoff R) z v + cutoff R z * fderiv ℝ Q z v := by
  have h1 : DifferentiableAt ℝ Q z := hQ.differentiable one_ne_zero z
  have h2 : DifferentiableAt ℝ (cutoff R) z := (contDiff_cutoff R).differentiable one_ne_zero z
  rw [fderiv_fun_mul h1 h2]
  simp

theorem tendsto_dKconv_cutoff (j ℓ : Fin 3) {Q : Space → ℝ} (hQ : ContDiff ℝ 1 Q) {M : ℝ}
    (hQb : ∀ z, |Q z| ≤ M) (hQi : Integrable Q)
    (hdb : ∀ z, |fderiv ℝ Q z (EuclideanSpace.single j 1)| ≤ M)
    (hdi : Integrable fun z => fderiv ℝ Q z (EuclideanSpace.single j 1)) (x : Space) :
    Tendsto (fun n : ℕ => dKconv j ℓ (fun z => Q z * cutoff ((n : ℝ) + 1) z) x) atTop
      (𝓝 (dKconv j ℓ Q x)) := by
  set w : Space := EuclideanSpace.single ℓ 1 with hw
  set e : Space := EuclideanSpace.single j 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  obtain ⟨B, hB0, hB⟩ := exists_fderiv_cutoff_bound
  have hpos : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n => by positivity
  set A : ℕ → Space → ℝ := fun n y => Kc w y * (cutoff ((n : ℝ) + 1) (x - y) *
    fderiv ℝ Q (x - y) e) with hA
  set Bn : ℕ → Space → ℝ := fun n y => Kc w y * (Q (x - y) *
    fderiv ℝ (cutoff ((n : ℝ) + 1)) (x - y) e) with hBn
  have hdQc : Continuous fun z => fderiv ℝ Q z e := continuous_fderiv_apply hQ e
  have hχc : ∀ n : ℕ, Continuous fun z => cutoff ((n : ℝ) + 1) z := fun n =>
    (contDiff_cutoff _).continuous
  have hχd : ∀ n : ℕ, Continuous fun z => fderiv ℝ (cutoff ((n : ℝ) + 1)) z e := fun n =>
    continuous_fderiv_apply (contDiff_cutoff _) e
  have hshift : ∀ {f : Space → ℝ}, Continuous f → Continuous fun y => f (x - y) := fun hf =>
    hf.comp (continuous_const.sub continuous_id)
  have hIA : ∀ n, Integrable (A n) := fun n => by
    have h := (integrable_Kc_mul_shift w x hdi hdb).norm
    refine h.mono' ((measurable_Kc w).mul
      (((hshift (hχc n)).mul (hshift hdQc)).measurable)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    simp only [hA, norm_mul, Real.norm_eq_abs]
    have h0 := cutoff_nonneg ((n : ℝ) + 1) (x - y)
    have h1 := cutoff_le_one ((n : ℝ) + 1) (x - y)
    rw [abs_of_nonneg h0]
    have : |Kc w y| * (cutoff ((n : ℝ) + 1) (x - y) * |fderiv ℝ Q (x - y) e|) ≤
        |Kc w y| * (1 * |fderiv ℝ Q (x - y) e|) := by gcongr
    refine this.trans (le_of_eq ?_)
    ring
  have hBb : ∀ n : ℕ, ∀ y, ‖Bn n y‖ ≤ B / ((n : ℝ) + 1) * |Kc w y * Q (x - y)| := fun n y => by
    simp only [hBn, norm_mul, Real.norm_eq_abs]
    have h1 := hB ((n : ℝ) + 1) (hpos n) (x - y) e
    rw [hen, mul_one] at h1
    have : |Kc w y| * (|Q (x - y)| * |fderiv ℝ (cutoff ((n : ℝ) + 1)) (x - y) e|) ≤
        |Kc w y| * (|Q (x - y)| * (B / ((n : ℝ) + 1))) := by gcongr
    refine this.trans (le_of_eq ?_)
    rw [abs_mul]; ring
  have hIQ : Integrable fun y => Kc w y * Q (x - y) := integrable_Kc_mul_shift w x hQi hQb
  have hIB : ∀ n, Integrable (Bn n) := fun n => by
    have h := (hIQ.norm.const_mul (B / ((n : ℝ) + 1)))
    refine h.mono' ((measurable_Kc w).mul
      (((hshift hQ.continuous).mul (hshift (hχd n))).measurable)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    simpa [Real.norm_eq_abs] using hBb n y
  have hsplit : ∀ n : ℕ, dKconv j ℓ (fun z => Q z * cutoff ((n : ℝ) + 1) z) x =
      (∫ y, A n y) + ∫ y, Bn n y := by
    intro n
    rw [← integral_add (hIA n) (hIB n)]
    unfold dKconv
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hA, hBn, fderiv_mul_cutoff hQ]
    ring
  have hlimA : Tendsto (fun n => ∫ y, A n y) atTop (𝓝 (dKconv j ℓ Q x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => |Kc w y * fderiv ℝ Q (x - y) e|) (fun n => (hIA n).aestronglyMeasurable)
      (integrable_Kc_mul_shift w x hdi hdb).abs (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · simp only [hA, Real.norm_eq_abs, abs_mul]
      have h0 := cutoff_nonneg ((n : ℝ) + 1) (x - y)
      have h1 := cutoff_le_one ((n : ℝ) + 1) (x - y)
      rw [abs_of_nonneg h0]
      calc |Kc w y| * (cutoff ((n : ℝ) + 1) (x - y) * |fderiv ℝ Q (x - y) e|)
          ≤ |Kc w y| * (1 * |fderiv ℝ Q (x - y) e|) := by gcongr
        _ = _ := by ring
    · have : (fun n : ℕ => A n y) =ᶠ[atTop] fun _ => Kc w y * fderiv ℝ Q (x - y) e := by
        filter_upwards [eventually_ge_atTop ⌈‖x - y‖⌉₊] with n hn
        have : ‖x - y‖ ≤ (n : ℝ) + 1 := by
          have := Nat.le_ceil ‖x - y‖
          have h2 : (⌈‖x - y‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        simp only [hA, cutoff_eq_one (hpos n) this, one_mul]
      exact tendsto_const_nhds.congr' this.symm
  have hlimB : Tendsto (fun n => ∫ y, Bn n y) atTop (𝓝 0) := by
    set G : ℝ := ∫ y, |Kc w y * Q (x - y)| with hG
    refine squeeze_zero_norm (fun n => ?_) (?_ : Tendsto (fun n : ℕ => B * G * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0))
    · have h := norm_integral_le_of_norm_le (hIQ.abs.const_mul (B / ((n : ℝ) + 1)))
        (Eventually.of_forall fun y => hBb n y) 
      refine h.trans (le_of_eq ?_)
      rw [integral_const_mul, hG]
      field_simp
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (B * G)
  have := hlimA.add hlimB
  simp only [add_zero] at this
  simpa only [hsplit] using this

theorem memLp_of_integrable_of_bound {Q : Space → ℝ} (hQi : Integrable Q) {M : ℝ}
    (hb : ∀ z, |Q z| ≤ M) {p : ℝ} (hp : 1 ≤ p) : MemLp Q (ENNReal.ofReal p) volume := by
  have hq0 : ENNReal.ofReal p ≠ 0 := by simpa using (by linarith : 0 < p)
  have hqt : ENNReal.ofReal p ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  rw [← memLp_norm_rpow_iff hQi.aestronglyMeasurable hq0 hqt, ENNReal.div_self hq0 hqt,
    memLp_one_iff_integrable]
  rw [ENNReal.toReal_ofReal (by linarith)]
  refine (hQi.norm.const_mul (M ^ (p - 1))).mono'
    ((hQi.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  have h0 : 0 ≤ ‖Q z‖ := norm_nonneg _
  have h1 : ‖Q z‖ ≤ M := by simpa [Real.norm_eq_abs] using hb z
  have : ‖Q z‖ ^ p = ‖Q z‖ ^ (p - 1) * ‖Q z‖ := by
    rw [← Real.rpow_add_one' h0 (by linarith)]; ring_nf
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), this]
  gcongr

theorem tendsto_eLpNorm_cutoff_sub {Q : Space → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hQ : MemLp Q (ENNReal.ofReal p) volume) :
    Tendsto (fun n : ℕ => eLpNorm (fun z => Q z * cutoff ((n : ℝ) + 1) z - Q z)
      (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hq0 : ENNReal.ofReal p ≠ 0 := by simpa using (by linarith : 0 < p)
  have hqt : ENNReal.ofReal p ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hp0 : 0 < p := by linarith
  have hfin : ∫⁻ z, ‖Q z‖ₑ ^ p ∂volume < (⊤ : ℝ≥0∞) := by
    have := hQ.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hQ.aestronglyMeasurable, hpr] at this
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.top_rpow_of_pos (by positivity)] at this
    exact lt_irrefl _ this
  have hmeas : ∀ n : ℕ, AEMeasurable (fun z => ‖Q z * cutoff ((n : ℝ) + 1) z - Q z‖ₑ ^ p) volume :=
    fun n => (((hQ.aestronglyMeasurable.mul
      (((contDiff_cutoff _).continuous).aestronglyMeasurable)).sub hQ.aestronglyMeasurable
      ).enorm.pow_const p)
  have hlim : Tendsto (fun n : ℕ => ∫⁻ z, ‖Q z * cutoff ((n : ℝ) + 1) z - Q z‖ₑ ^ p ∂volume)
      atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := volume)
      (F := fun (n : ℕ) z => ‖Q z * cutoff ((n : ℝ) + 1) z - Q z‖ₑ ^ p)
      (f := fun _ => (0 : ℝ≥0∞)) (bound := fun z => ‖Q z‖ₑ ^ p) hmeas ?_ hfin.ne ?_
    · simpa using this
    · intro n
      refine Eventually.of_forall fun z => ?_
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      have h0 := cutoff_nonneg ((n : ℝ) + 1) z
      have h1 := cutoff_le_one ((n : ℝ) + 1) z
      have : Q z * cutoff ((n : ℝ) + 1) z - Q z = Q z * (cutoff ((n : ℝ) + 1) z - 1) := by ring
      rw [this, enorm_mul]
      calc ‖Q z‖ₑ * ‖cutoff ((n : ℝ) + 1) z - 1‖ₑ ≤ ‖Q z‖ₑ * 1 := by
            gcongr
            rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
            have : -(cutoff ((n : ℝ) + 1) z - 1) ≤ 1 := by linarith
            simpa using ENNReal.ofReal_le_ofReal this
        _ = _ := mul_one _
    · refine Eventually.of_forall fun z => ?_
      have : (fun n : ℕ => ‖Q z * cutoff ((n : ℝ) + 1) z - Q z‖ₑ ^ p) =ᶠ[atTop] fun _ => 0 := by
        filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
        have : ‖z‖ ≤ (n : ℝ) + 1 := by
          have := Nat.le_ceil ‖z‖
          have h2 : (⌈‖z‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        rw [cutoff_eq_one (by positivity) this]
        simp [ENNReal.zero_rpow_of_pos hp0]
      exact tendsto_const_nhds.congr' this.symm
  have e : ∀ n : ℕ, eLpNorm (fun z => Q z * cutoff ((n : ℝ) + 1) z - Q z) (ENNReal.ofReal p)
      volume = (∫⁻ z, ‖Q z * cutoff ((n : ℝ) + 1) z - Q z‖ₑ ^ p ∂volume) ^ (1 / p) := fun n => by
    have hmq : AEStronglyMeasurable (fun z => Q z * cutoff ((n : ℝ) + 1) z - Q z) volume :=
      (hQ.aestronglyMeasurable.mul ((contDiff_cutoff _).continuous.aestronglyMeasurable)).sub
        hQ.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hmq, hpr]
  simp only [e]
  have h2 := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0 |>.comp hlim
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p)] at h2
  exact h2

/-- **C¹ bridge for `cube_riesz_repr`** (advisory A24, C1): the `L^p` extension `T` of
`g ↦ (∂_jK^ℓ) * g` from `C¹_c` agrees almost everywhere with the convolution integral
`dKconv j ℓ Q = ∫ K^ℓ(y) ∂_jQ(x - y) dy` on every `Q ∈ C¹` with `Q`, `∂_jQ` integrable and
bounded (cutoff `Q χ_R`, continuity of `T`, dominated convergence, an a.e. subsequence). -/
theorem cube_riesz_C1_bridge (j ℓ : Fin 3) {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (T : Lp ℝ (ENNReal.ofReal p) (volume : Measure Space) →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (volume : Measure Space))
    (hT : ∀ g : Space → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      ∀ hg : MemLp g (ENNReal.ofReal p) volume, ⇑(T (hg.toLp g)) =ᵐ[volume] dKconv j ℓ g)
    {Q : Space → ℝ} (hQ : ContDiff ℝ 1 Q) {M : ℝ} (hQb : ∀ z, |Q z| ≤ M) (hQi : Integrable Q)
    (hdb : ∀ z, |fderiv ℝ Q z (EuclideanSpace.single j 1)| ≤ M)
    (hdi : Integrable fun z => fderiv ℝ Q z (EuclideanSpace.single j 1))
    (hQp : MemLp Q (ENNReal.ofReal p) volume) :
    ⇑(T (hQp.toLp Q)) =ᵐ[volume] dKconv j ℓ Q := by
  have hp1 : 1 ≤ p := by linarith
  have hpos : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n => by positivity
  set Qn : ℕ → Space → ℝ := fun n z => Q z * cutoff ((n : ℝ) + 1) z with hQn
  have hcd : ∀ n, ContDiff ℝ 1 (Qn n) := fun n => hQ.mul (contDiff_cutoff _)
  have hcs : ∀ n, HasCompactSupport (Qn n) := fun n =>
    (hasCompactSupport_cutoff (hpos n)).mul_left
  have hmem : ∀ n, MemLp (Qn n) (ENNReal.ofReal p) volume := fun n =>
    (hcd n).continuous.memLp_of_hasCompactSupport (hcs n)
  have hlp : Tendsto (fun n => (hmem n).toLp (Qn n)) atTop (𝓝 (hQp.toLp Q)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_cutoff_sub hp1 hQp).congr fun n => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hmem n).coeFn_toLp, hQp.coeFn_toLp] with z h2 h3
    simp only [Pi.sub_apply, h2, h3]
    rfl
  have hTlp := (T.continuous.tendsto _).comp hlp
  have hmeas := tendstoInMeasure_of_tendsto_Lp (μ := (volume : Measure Space)) hTlp
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂(volume : Measure Space), ∀ k,
      (T ((hmem (ns k)).toLp (Qn (ns k)))) x = dKconv j ℓ (Qn (ns k)) x :=
    ae_all_iff.2 fun k => hT _ (hcd _) (hcs _) (hmem _)
  filter_upwards [hall, hae] with x h1 h2
  have hlim1 : Tendsto (fun k => (T ((hmem (ns k)).toLp (Qn (ns k)))) x) atTop
      (𝓝 ((T (hQp.toLp Q)) x)) := h2
  have hlim2 : Tendsto (fun k => dKconv j ℓ (Qn (ns k)) x) atTop (𝓝 (dKconv j ℓ Q x)) :=
    (tendsto_dKconv_cutoff j ℓ hQ hQb hQi hdb hdi x).comp hns.tendsto_atTop
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun k => (h1 k).symm)

end TerminalFieldCoulomb.Cube
