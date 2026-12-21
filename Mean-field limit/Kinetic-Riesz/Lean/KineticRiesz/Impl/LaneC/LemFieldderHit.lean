module

public import KineticRiesz.Impl.LaneC.LemFieldderFlow
public import KineticRiesz.Impl.LaneC.PairFlow
public import KineticRiesz.Impl.LaneB.Vacuum

/-!
# sec:geometry#hits (S5), unshifted: the first-hit bound

Consumer: lem:fieldder, "for `n ∈ {i,k}` integrate in `j` first, using the first hit bound"
(l.2266-2268), via `∫ 1_hit ω² ≤ C r^d` (sec:geometry, l.2031). Route: `Z_{u,t}` is antilipschitz,
because its inverse `Z_{t,u}` has a bounded Jacobian. Velocities drift by at most `C T`, so the
envelope of `ω²` applies at the image velocity.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.Holtsmark

variable {d : ℕ}

/-- Inverse, uniform Lipschitz bound and bounded velocity drift of the two-time flow. -/
theorem flowAt_inv_lip_drift (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    (∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z, flowAt Z t u (flowAt Z u t z) = z) ∧
    (∃ Lf : ℝ≥0, ∀ a b, LipschitzWith Lf (flowAt Z a b)) ∧
    (∃ P : ℝ, 0 ≤ P ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z,
      ‖(flowAt Z u t z).2 - z.2‖ ≤ P) := by
  obtain ⟨C, H, D, Y, hIs, hY, hZY, -, hHb, -⟩ := zf_holtsmark hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hD, -, -, ⟨Lj, hLj⟩⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  have hfa : ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, flowAt Z u t = Y t u := by
    intro u hu t ht
    funext z
    have hpu : ((projIcc 0 (T : ℝ) T.2 u : Icc (0 : ℝ) T) : ℝ) = u :=
      congrArg Subtype.val (projIcc_of_mem T.2 hu)
    have hpt : ((projIcc 0 (T : ℝ) T.2 t : Icc (0 : ℝ) T) : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem T.2 ht)
    simp only [flowAt, hZY, hpu, hpt]
  refine ⟨fun u hu t ht z => ?_, ⟨Lj.toNNReal, fun a b => ?_⟩,
    ⟨C * T, by positivity, fun u hu t ht z => ?_⟩⟩
  · rw [hfa u hu t ht, hfa t ht u hu, ← hIs.group_law hY ht hu ht, hY.self_eq ht]
  · refine lipschitzWith_of_nnnorm_fderiv_le (fun z => (hD a b z).differentiableAt) fun z => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (hLj a b z).trans (le_max_left _ _)
  · rw [hfa u hu t ht]
    have he := (hY t ht z).2 u hu
    have hcont : ContinuousOn (fun r => H r (Y t r z)) (Icc 0 (T : ℝ)) :=
      hIs.cont.comp_continuousOn (continuousOn_id.prodMk (hY t ht z).1)
    have hsub : uIcc t u ⊆ Icc 0 (T : ℝ) := uIcc_subset_Icc ht hu
    have hii : IntervalIntegrable (fun r => H r (Y t r z)) volume t u :=
      (hcont.mono hsub).intervalIntegrable
    have e : (Y t u z).2 - z.2 = ∫ r in t..u, (H r (Y t r z)).2 := by
      rw [he]
      have := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).intervalIntegral_comp_comm hii
      simp only [ContinuousLinearMap.coe_snd'] at this
      rw [this]
      simp
    rw [e]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (C : ℝ)) fun r _ => hHb r _).trans ?_
    have : |u - t| ≤ T := by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2, ht.1, ht.2]
    exact mul_le_mul_of_nonneg_left this C.2

/-- **First-hit bound** (sec:geometry, l.2031, unshifted): uniformly in `u, t ∈ [0,T]`,
`y` and `r`, `∫ 1{|X_{u,t}(z) - y| ≤ 2r} ω_t²(z) dz ≤ C |B_{2r}|`. -/
theorem hit_first_unshifted (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ (y : Pos d) (r : ℝ),
      ∫⁻ z, (closedBall y (2 * r)).indicator 1 ((flowAt Z u t z).1) *
          ENNReal.ofReal (shearWeight w t z) ≤
        C * volume (closedBall (0 : Pos d) (2 * r)) := by
  obtain ⟨hinv, ⟨Lf, hLf⟩, ⟨P, hP0, hP⟩⟩ := flowAt_inv_lip_drift hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨-, hc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Cm, M, hCm, hM, hEnv⟩ := KineticRiesz.Impl.LaneB.Vacuum.envelope_L1_Linfty hw
  obtain ⟨m, hmm, hmi, hmb, hmI, hmw⟩ := hEnv P hP0
  obtain ⟨A, hA⟩ := KineticRiesz.Impl.LaneC.PairFlow.lintegral_comp_le_of_antilipschitz d
  refine ⟨((A * Lf : ℝ≥0) : ℝ≥0∞) ^ (d + d) * ENNReal.ofReal (Cm * (1 + P) ^ d),
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ENNReal.ofReal_lt_top,
    fun u hu t ht y r => ?_⟩
  have hΦc : Continuous (flowAt Z u t) :=
    hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hanti : AntilipschitzWith Lf (flowAt Z u t) := by
    refine AntilipschitzWith.of_le_mul_dist fun x x' => ?_
    have h := (hLf t u).dist_le_mul (flowAt Z u t x) (flowAt Z u t x')
    rwa [hinv u hu t ht, hinv u hu t ht] at h
  set G : Phase d → ℝ≥0∞ := fun p =>
    (closedBall y (2 * r)).indicator 1 p.1 * ENNReal.ofReal (m p.2) with hG
  have hGm : Measurable G :=
    ((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp (hmm.comp measurable_snd))
  have hle : ∀ z, (closedBall y (2 * r)).indicator 1 ((flowAt Z u t z).1) *
      ENNReal.ofReal (shearWeight w t z) ≤ G (flowAt Z u t z) := by
    intro z
    have hw' : shearWeight w t (z.1, z.2) ≤ m (flowAt Z u t z).2 :=
      hmw t z.1 (flowAt Z u t z).2 z.2 (by rw [norm_sub_rev]; exact hP u hu t ht z)
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hw')
  refine (lintegral_mono hle).trans ((hA hanti hΦc.measurable hGm).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have hprod : ∫⁻ p, G p = volume (closedBall y (2 * r)) * ∫⁻ v, ENNReal.ofReal (m v) := by
    rw [Measure.volume_eq_prod, show (fun p => G p) = fun p : Pos d × Pos d =>
      (closedBall y (2 * r)).indicator 1 p.1 * ENNReal.ofReal (m p.2) from rfl,
      lintegral_prod_mul (f := (closedBall y (2 * r)).indicator 1)
        (g := fun v => ENNReal.ofReal (m v))
        ((measurable_const.indicator measurableSet_closedBall).aemeasurable)
        ((ENNReal.measurable_ofReal.comp hmm).aemeasurable),
      lintegral_indicator_one measurableSet_closedBall]
  have hmI' : ∫⁻ v, ENNReal.ofReal (m v) ≤ ENNReal.ofReal (Cm * (1 + P) ^ d) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hmi (Eventually.of_forall fun v => (hmb v).1)]
    exact ENNReal.ofReal_le_ofReal hmI
  rw [hprod, Measure.addHaar_closedBall_center, mul_comm]
  exact mul_le_mul' hmI' le_rfl

end KineticRiesz.Impl.LaneC.LemFieldderAux
