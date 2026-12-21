module

public import KineticRiesz.Impl.LaneC.LemFieldderWeighted
public import KineticRiesz.Impl.LaneC.LemFieldderShiftHit

/-!
# Shifted eq:weighted, velocity shift (sec:geometry, l.2039-2045 and l.2034-2037)

`psi_map` packages the change of variables `z ↦ (x, (x - X_{u,t}(z))/τ)` of
`hit_weighted_unshifted` as a reusable statement. `hit_weighted_velShift` composes it with the
velocity-fiber shift `v ↦ v - S(x,v)`. This file is the B-independent core of the eq:vel case.
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz KineticRiesz.LaneC.Sec2

variable {d : ℕ}

/-- The near-shear change of variables `Ψ` for lags `0 ≤ t-u ≤ τ₀`: `Ψ` is 2-antilipschitz, keeps
`x`, satisfies `Ψ.1 - τ Ψ.2 = X_{u,t}`, and moves `v` by at most `Cr T`. -/
theorem psi_map (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, u ≤ t →
      t - u ≤ τ₀ → ∃ Ψ : Phase d → Phase d, AntilipschitzWith 2 Ψ ∧ Measurable Ψ ∧
        ∀ z, (Ψ z).1 = z.1 ∧ (Ψ z).1 - (t - u) • (Ψ z).2 = (flowAt Z u t z).1 ∧
          ‖(Ψ z).2 - z.2‖ ≤ Cr * T := by
  obtain ⟨Cr, hCr0, hCr⟩ := flowAt_row hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hD, hc, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨1 / (2 * (Cr + 1)), by positivity, Cr, hCr0, fun u hu t ht hut hτ₀ => ?_⟩
  set τ := t - u with hτdef
  have hτ0 : 0 ≤ τ := by linarith
  have hτT : τ ≤ T := by linarith [ht.2, hu.1]
  set Ψ : Phase d → Phase d := fun z =>
    if τ = 0 then z else (z.1, τ⁻¹ • (z.1 - (flowAt Z u t z).1)) with hΨ
  have hXc : Continuous fun z => flowAt Z u t z :=
    hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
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
  refine ⟨Ψ, hanti, hΨm, fun z => ?_⟩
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

/-- **eq:weighted** for the velocity-shifted flow `X_{u,t}(x, v - S(x,v))`, with `S` measurable,
`1/2`-Lipschitz in `v` at fixed `x`, and `|S| ≤ Cu`. -/
theorem hit_weighted_velShift (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z) {α : ℝ} (hα0 : 0 ≤ α)
    (hαd : α < d) (Cu : ℝ) (hCu : 0 ≤ Cu) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, u ≤ t →
      t - u ≤ τ₀ → ∀ (y y' : Pos d) (r : ℝ), 0 < r → r ≤ 1 →
      ∀ S : Phase d → Pos d, Measurable S →
      (∀ x a b, ‖S (x, a) - S (x, b)‖ ≤ 1 / 2 * ‖a - b‖) → (∀ z, ‖S z‖ ≤ Cu) →
      ∫⁻ z, (closedBall y (2 * r)).indicator 1 ((flowAt Z u t (z.1, z.2 - S z)).1) *
          ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α)) * ENNReal.ofReal (shearWeight w t z) ≤
        ENNReal.ofReal (C * r ^ d * (r + (t - u)) ^ (-α)) := by
  obtain ⟨τ₀, hτ₀0, Cr, hCr0, hΨ⟩ := psi_map hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨Cm, Mm, hCm, hMm, hEnv⟩ := KineticRiesz.Impl.LaneB.Vacuum.envelope_L1_Linfty hw
  obtain ⟨m, hmm, hmi, hmb, hmI, hmw⟩ := hEnv (Cr * T + Cu) (by positivity)
  obtain ⟨Cg, hCg0, hCg⟩ := model_weighted_bound hα0 hαd hmm hmb hmi hmI T T.2
  obtain ⟨A, hA⟩ := KineticRiesz.Impl.LaneC.PairFlow.lintegral_comp_le_of_antilipschitz d
  obtain ⟨A₁, hA₁⟩ := lintegral_fiber_vel_le d
  refine ⟨τ₀, hτ₀0, ((A₁ * 2 : ℝ≥0) : ℝ) ^ d * (((A * 2 : ℝ≥0) : ℝ) ^ (d + d) * Cg),
    by positivity, fun u hu t ht hut hτ y y' r hr0 hr1 S hSm hSl hSb => ?_⟩
  obtain ⟨Ψ, hanti, hΨm, hΨp⟩ := hΨ u hu t ht hut hτ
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
  have hFm : Measurable fun p => G (Ψ p) := hGm.comp hΨm
  have hdom : ∀ z : Phase d, (closedBall y (2 * r)).indicator 1
      ((flowAt Z u t (z.1, z.2 - S z)).1) * ENNReal.ofReal (1 + ‖z.1 - y'‖ ^ (-α)) *
        ENNReal.ofReal (shearWeight w t z) ≤
      (fun p => G (Ψ p)) (z.1, (fun x v => v - S (x, v)) z.1 z.2) := by
    intro z
    obtain ⟨k1, k2, k3⟩ := hΨp (z.1, z.2 - S z)
    simp only [hG]
    rw [k2, k1]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    refine hmw t z.1 (Ψ (z.1, z.2 - S z)).2 z.2 ?_
    have e : z.2 - (Ψ (z.1, z.2 - S z)).2 =
        S z - ((Ψ (z.1, z.2 - S z)).2 - (z.1, z.2 - S z).2) := by simp only; abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [hSb z, k3])
  have hφ : ∀ x, AntilipschitzWith 2 ((fun x v => v - S (x, v)) x) := fun x =>
    antilipschitz_sub_of_half (S := fun v => S (x, v)) (fun a b => hSl x a b)
  have hφm : Measurable fun z : Phase d => (fun x v => v - S (x, v)) z.1 z.2 :=
    measurable_snd.sub (hSm.comp (measurable_fst.prodMk measurable_snd))
  refine (lintegral_mono hdom).trans ((hA₁ hφ hφm hFm).trans ?_)
  refine (mul_le_mul' le_rfl ((hA hanti hΨm hGm).trans
    (mul_le_mul' le_rfl (hCg y y' τ r hτ0 hτT hr0 hr1)))).trans (le_of_eq ?_)
  rw [show ((A₁ * 2 : ℝ≥0) : ℝ) ^ d * (((A * 2 : ℝ≥0) : ℝ) ^ (d + d) * Cg) * r ^ d *
      (r + τ) ^ (-α) = ((A₁ * 2 : ℝ≥0) : ℝ) ^ d * (((A * 2 : ℝ≥0) : ℝ) ^ (d + d) *
        (Cg * r ^ d * (r + τ) ^ (-α))) by ring,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((A₁ * 2 : ℝ≥0) : ℝ) ^ d),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((A * 2 : ℝ≥0) : ℝ) ^ (d + d)),
    ← NNReal.coe_pow, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_pow, ENNReal.coe_pow]

end KineticRiesz.Impl.LaneC.LemFieldderAux
