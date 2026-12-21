module

public import KineticRiesz.Impl.LaneC.ShiftsPointwise
public import KineticRiesz.Impl.LaneC.LemFieldderKbound
public import KineticRiesz.Impl.LaneC.LemFieldderKsharp
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import KineticRiesz.Impl.LaneC.LemFieldderShiftDiff
public import KineticRiesz.Impl.LaneC.LemFieldderVelJac
public import KineticRiesz.Impl.LaneC.ShiftsEDVal

/-!
# prop:gradient, node G6-Q (part 0): the Hessian of `K_r` and the velocity-Lipschitz position flow

Author B. Facts needed for the removal error of the `Q`-pairs (source l.2552-2566, velocity kind), where the pair term contains `∇K_r`:
* `Kr_iter2_le`: `‖D² K_L‖ ≤ A L^{-(3+s)}` for `0 < L ≤ 1/2` (Leibniz rule for `c • K`, `c = χ(·/L) - χ(2·/L)`, with `KernelBounds` up to order two).
* `Kr_grad_sub_le_hit`: `‖D K_r(a) - D K_r(b)‖ ≤ C r^{-(3+s)} ‖a-b‖ (1_{|a| ≤ 2r} + 1_{|b| ≤ 2r})` (mean value and support).
* `flowPos_vel_lip`: the position component of the two-time flow is `C |u-t|`-Lipschitz in the initial velocity.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal ContDiff

variable {d : ℕ}

/-- All iterated derivatives of the radial cutoff are bounded (compact support). -/
theorem chi_iter_bdd {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ M := by
  have hχs : HasCompactSupport χ := HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) 2)
    (fun x hx => hχ.2.2.2.2 x (by simpa using hx))
  have hcont : Continuous fun x => iteratedFDeriv ℝ i χ x :=
    hχ.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support (hχs.iteratedFDeriv i)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- Iterated derivatives of a dilated cutoff: `‖D^i (χ(a ·))‖ ≤ M |a|^i`. -/
theorem chi_comp_smul_iter {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) (i : ℕ) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ M) (a : ℝ) (x : Pos d) :
    ‖iteratedFDeriv ℝ i (fun y => χ (a • y)) x‖ ≤ M * |a| ^ i := by
  have hg : (fun y : Pos d => χ (a • y)) = χ ∘ (a • ContinuousLinearMap.id ℝ (Pos d)) := by
    funext y; simp
  rw [hg, ContinuousLinearMap.iteratedFDeriv_comp_right _ hχ.1 x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hn : ‖a • ContinuousLinearMap.id ℝ (Pos d)‖ ≤ |a| := by
    refine (norm_smul_le a (ContinuousLinearMap.id ℝ (Pos d))).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  exact mul_le_mul (hM _) (pow_le_pow_left₀ (norm_nonneg _) hn i) (pow_nonneg (norm_nonneg _) _)
    ((norm_nonneg _).trans (hM 0))


/-- **Second derivative of `K_L`.** `‖D² K_L‖ ≤ A L^{-(3+s)}` for `0 < L ≤ 1/2` (Leibniz rule for `c • K`, `c = χ(·/L) - χ(2·/L)`). -/
theorem Kr_iter2_le {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ L : ℝ, 0 < L → L ≤ 1 / 2 → ∀ y : Pos d,
      ‖iteratedFDeriv ℝ 2 (Kr K χ L) y‖ ≤ A * L ^ (-(3 + s)) := by
  obtain ⟨A0, hA0, h0⟩ := kernel_deriv_le_alpha hd hs hKb (α := 1 + s) (r₀ := 1 / 2) le_rfl (by norm_num) 0
    (by norm_num)
  obtain ⟨A1, hA1, h1⟩ := kernel_deriv_le_alpha hd hs hKb (α := 1 + s) (r₀ := 1 / 2) le_rfl (by norm_num) 1
    (by norm_num)
  obtain ⟨A2, hA2, h2⟩ := kernel_deriv_le_alpha hd hs hKb (α := 1 + s) (r₀ := 1 / 2) le_rfl (by norm_num) 2
    (by norm_num)
  obtain ⟨M0, hM00, hM0⟩ := chi_iter_bdd hχ 0
  obtain ⟨M1, hM10, hM1⟩ := chi_iter_bdd hχ 1
  obtain ⟨M2, hM20, hM2⟩ := chi_iter_bdd hχ 2
  refine ⟨2 * M0 * A2 + 6 * M1 * A1 + 5 * M2 * A0, by positivity, fun L hL hL2 y => ?_⟩
  have hLp : ∀ p : ℝ, 0 ≤ L ^ p := fun p => Real.rpow_nonneg hL.le p
  have hnn : 0 ≤ (2 * M0 * A2 + 6 * M1 * A1 + 5 * M2 * A0) * L ^ (-(3 + s)) :=
    mul_nonneg (by positivity) (hLp _)
  by_cases hy : ‖y‖ < L / 2
  · rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (Kr_eventually_zero_near hχ hL hy) 2).eq_of_nhds,
      iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
    simpa using hnn
  replace hy : L / 2 ≤ ‖y‖ := not_lt.1 hy
  have hy0 : y ≠ 0 := by
    intro h; rw [h, norm_zero] at hy; linarith
  have hopen : IsOpen ({0}ᶜ : Set (Pos d)) := isOpen_compl_singleton
  have hnhds : ∀ᶠ y' in 𝓝 y, y' ∈ ({0}ᶜ : Set (Pos d)) := hopen.mem_nhds hy0
  set c : Pos d → ℝ := fun y' => χ (L⁻¹ • y') - χ ((2 / L) • y') with hc
  have hc1 : ContDiff ℝ 2 (fun y' : Pos d => χ (L⁻¹ • y')) :=
    (hχ.1.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_const_smul _)
  have hc2 : ContDiff ℝ 2 (fun y' : Pos d => χ ((2 / L) • y')) :=
    (hχ.1.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_const_smul _)
  have hcd : ContDiff ℝ 2 c := hc1.sub hc2
  have hev : Kr K χ L =ᶠ[𝓝 y] fun y' => c y' • K y' := by
    filter_upwards [hnhds] with y' hy'
    have : y' ≠ 0 := hy'
    simp [Kr, this, hc]
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev 2).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen 2 hopen hy0]
  have hle := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (s := ({0}ᶜ : Set (Pos d))) (N := 2)
    hcd.contDiffOn hK2 hopen.uniqueDiffOn hy0 (n := 2) (by norm_num)
  refine hle.trans ?_
  have hD : ∀ (i : ℕ) (F : Pos d → ℝ), iteratedFDerivWithin ℝ i F ({0}ᶜ : Set (Pos d)) y =
      iteratedFDeriv ℝ i F y := fun i F => iteratedFDerivWithin_of_isOpen i hopen hy0
  have hDK : ∀ (i : ℕ), iteratedFDerivWithin ℝ i K ({0}ᶜ : Set (Pos d)) y = iteratedFDeriv ℝ i K y :=
    fun i => iteratedFDerivWithin_of_isOpen i hopen hy0
  have hDc : ∀ (i : ℕ), iteratedFDerivWithin ℝ i c ({0}ᶜ : Set (Pos d)) y = iteratedFDeriv ℝ i c y :=
    fun i => iteratedFDerivWithin_of_isOpen i hopen hy0
  simp only [hDK, hDc]
  have hcsub : ∀ i : ℕ, i ≤ 2 → iteratedFDeriv ℝ i c y =
      iteratedFDeriv ℝ i (fun y' => χ (L⁻¹ • y')) y - iteratedFDeriv ℝ i (fun y' => χ ((2 / L) • y')) y :=
    fun i hi => iteratedFDeriv_sub_apply (hc1.contDiffAt.of_le (by exact_mod_cast hi))
      (hc2.contDiffAt.of_le (by exact_mod_cast hi))
  have hLi : |L⁻¹| = L⁻¹ := abs_of_pos (inv_pos.2 hL)
  have h2L : |2 / L| = 2 * L⁻¹ := by rw [abs_of_pos (by positivity), div_eq_mul_inv]
  have hc0 : ‖iteratedFDeriv ℝ 0 c y‖ ≤ 2 * M0 := by
    rw [hcsub 0 (by norm_num)]
    refine (norm_sub_le _ _).trans ?_
    have a1 := chi_comp_smul_iter hχ 0 hM0 L⁻¹ y
    have a2 := chi_comp_smul_iter hχ 0 hM0 (2 / L) y
    simp only [pow_zero, mul_one] at a1 a2
    linarith
  have hc1' : ‖iteratedFDeriv ℝ 1 c y‖ ≤ 3 * M1 * L⁻¹ := by
    rw [hcsub 1 (by norm_num)]
    refine (norm_sub_le _ _).trans ?_
    have a1 := chi_comp_smul_iter hχ 1 hM1 L⁻¹ y
    have a2 := chi_comp_smul_iter hχ 1 hM1 (2 / L) y
    rw [hLi, pow_one] at a1
    rw [h2L, pow_one] at a2
    linarith
  have hc2' : ‖iteratedFDeriv ℝ 2 c y‖ ≤ 5 * M2 * (L⁻¹) ^ 2 := by
    rw [hcsub 2 (by norm_num)]
    refine (norm_sub_le _ _).trans ?_
    have a1 := chi_comp_smul_iter hχ 2 hM2 L⁻¹ y
    have a2 := chi_comp_smul_iter hχ 2 hM2 (2 / L) y
    rw [hLi] at a1
    rw [h2L, mul_pow] at a2
    nlinarith [sq_nonneg L⁻¹]
  have hK0 : ‖iteratedFDeriv ℝ 0 K y‖ ≤ A0 * L ^ (-(1 + s)) := by
    have := h0 L hL hL2 y hy
    simpa using this
  have hK1 : ‖iteratedFDeriv ℝ 1 K y‖ ≤ A1 * L ^ (-(2 + s)) := by
    have := h1 L hL hL2 y hy
    have e : -(1 + s + ((1 : ℕ) : ℝ)) = -(2 + s) := by push_cast; ring
    rwa [e] at this
  have hK2' : ‖iteratedFDeriv ℝ 2 K y‖ ≤ A2 * L ^ (-(3 + s)) := by
    have := h2 L hL hL2 y hy
    have e : -(1 + s + ((2 : ℕ) : ℝ)) = -(3 + s) := by push_cast; ring
    rwa [e] at this
  have hp1 : L⁻¹ * L ^ (-(2 + s)) = L ^ (-(3 + s)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hL]; congr 1; ring
  have hp2 : (L⁻¹) ^ 2 * L ^ (-(1 + s)) = L ^ (-(3 + s)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
    congr 1; push_cast; ring
  have hsum : ∑ i ∈ Finset.range (2 + 1), ((Nat.choose 2 i : ℕ) : ℝ) * ‖iteratedFDeriv ℝ i c y‖ *
      ‖iteratedFDeriv ℝ (2 - i) K y‖ =
      ‖iteratedFDeriv ℝ 0 c y‖ * ‖iteratedFDeriv ℝ 2 K y‖ +
        2 * (‖iteratedFDeriv ℝ 1 c y‖ * ‖iteratedFDeriv ℝ 1 K y‖) +
        ‖iteratedFDeriv ℝ 2 c y‖ * ‖iteratedFDeriv ℝ 0 K y‖ := by
    simp [Finset.sum_range_succ, Nat.choose]
    ring
  rw [hsum]
  have t0 : ‖iteratedFDeriv ℝ 0 c y‖ * ‖iteratedFDeriv ℝ 2 K y‖ ≤ 2 * M0 * (A2 * L ^ (-(3 + s))) :=
    mul_le_mul hc0 hK2' (norm_nonneg _) (by positivity)
  have t1 : ‖iteratedFDeriv ℝ 1 c y‖ * ‖iteratedFDeriv ℝ 1 K y‖ ≤
      3 * M1 * L⁻¹ * (A1 * L ^ (-(2 + s))) :=
    mul_le_mul hc1' hK1 (norm_nonneg _) (by positivity)
  have t2 : ‖iteratedFDeriv ℝ 2 c y‖ * ‖iteratedFDeriv ℝ 0 K y‖ ≤
      5 * M2 * (L⁻¹) ^ 2 * (A0 * L ^ (-(1 + s))) :=
    mul_le_mul hc2' hK0 (norm_nonneg _) (by positivity)
  have e1 : 3 * M1 * L⁻¹ * (A1 * L ^ (-(2 + s))) = 3 * M1 * A1 * L ^ (-(3 + s)) := by
    rw [← hp1]; ring
  have e2 : 5 * M2 * (L⁻¹) ^ 2 * (A0 * L ^ (-(1 + s))) = 5 * M2 * A0 * L ^ (-(3 + s)) := by
    rw [← hp2]; ring
  linarith [t0, t1, t2, e1, e2]


/-- **Lipschitz bound of `D K_r` with support.** From `‖D² K_r‖ ≤ A r^{-(3+s)}` and `D K_r = 0` off the `2r`-ball. -/
theorem Kr_grad_sub_le_hit {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hχ : IsRadialCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ a b : Pos d,
      ‖fderiv ℝ (Kr K χ r) a - fderiv ℝ (Kr K χ r) b‖ ≤ C * r ^ (-(3 + s)) * ‖a - b‖ *
        ((Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 a +
          (Metric.closedBall (0 : Pos d) (2 * r)).indicator 1 b) := by
  obtain ⟨A, hA0, hA⟩ := Kr_iter2_le hd hs hK2 hKb hχ
  refine ⟨A, hA0, fun r hr hr2 a b => ?_⟩
  have hc0 : 0 ≤ A * r ^ (-(3 + s)) := mul_nonneg hA0 (Real.rpow_nonneg hr.le _)
  have hKd : ContDiff ℝ 2 (Kr K χ r) := Kr_contDiff hχ hK2 hr
  have hg : Differentiable ℝ (fderiv ℝ (Kr K χ r)) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ (Kr K χ r)) := hKd.fderiv_right (m := 1) (by norm_num)
    exact h1.differentiable one_ne_zero
  have hfd : ∀ y, ‖fderiv ℝ (fderiv ℝ (Kr K χ r)) y‖ ≤ A * r ^ (-(3 + s)) := by
    intro y
    have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := Kr K χ r) (x := y) (n := 1)
    rw [norm_iteratedFDeriv_one] at h1
    rw [h1]
    exact hA r hr hr2 y
  have hlip : ‖fderiv ℝ (Kr K χ r) a - fderiv ℝ (Kr K χ r) b‖ ≤ A * r ^ (-(3 + s)) * ‖a - b‖ :=
    norm_sub_le_of_fderiv_bound hg hfd a b
  have hfar : ∀ y : Pos d, 2 * r < ‖y‖ → fderiv ℝ (Kr K χ r) y = 0 := fun y hy => by
    rw [(Kr_eventually_zero_far hχ hr hy).fderiv_eq]
    simp
  have hia : 0 ≤ (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ) a :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hib : 0 ≤ (Metric.closedBall (0 : Pos d) (2 * r)).indicator (1 : Pos d → ℝ) b :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hX0 : 0 ≤ A * r ^ (-(3 + s)) * ‖a - b‖ := mul_nonneg hc0 (norm_nonneg _)
  by_cases ha : a ∈ Metric.closedBall (0 : Pos d) (2 * r)
  · rw [indicator_of_mem ha, Pi.one_apply]
    exact hlip.trans (le_mul_of_one_le_right hX0 (by linarith))
  · by_cases hb : b ∈ Metric.closedBall (0 : Pos d) (2 * r)
    · rw [indicator_of_mem hb, Pi.one_apply]
      exact hlip.trans (le_mul_of_one_le_right hX0 (by linarith))
    · have hfa : 2 * r < ‖a‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at ha; exact ha
      have hfb : 2 * r < ‖b‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hb; exact hb
      rw [hfar a hfa, hfar b hfb, sub_zero, norm_zero]
      exact mul_nonneg hX0 (add_nonneg hia hib)

section Regular

variable (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK : ℝ}
    (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) {T : ℝ≥0}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)

include hd hs hK2 hKb hr hw hsol hZ in
/-- **Position flow is `C|u-t|`-Lipschitz in the initial velocity.** -/
theorem flowPos_vel_lip :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ u ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ (x v₁ v₂ : Pos d),
      ‖(flowAt Zf u t (x, v₁)).1 - (flowAt Zf u t (x, v₂)).1‖ ≤ Cq * |u - t| * ‖v₁ - v₂‖ := by
  obtain ⟨Cq, hCq, hq⟩ := flowAt_velJac_quant hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨hD, -, -, -⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨Cq, hCq, fun u hu t ht x v₁ v₂ => ?_⟩
  have hdiff : Differentiable ℝ (fun v' : Pos d => (flowAt Zf u t (x, v')).1) := fun v' =>
    (velJac_hasFDerivAt (hD u t (x, v'))).differentiableAt
  have hb : ∀ v' : Pos d, ‖fderiv ℝ (fun v'' : Pos d => (flowAt Zf u t (x, v'')).1) v'‖ ≤ Cq * |u - t| := by
    intro v'
    rw [(velJac_hasFDerivAt (hD u t (x, v'))).fderiv]
    exact velJacAt_norm_le (Zf := Zf) (x, v') (hq u hu t ht (x, v') (x, v')).1
  exact norm_sub_le_of_fderiv_bound hdiff hb v₁ v₂

end Regular

end KineticRiesz.Impl.LaneC.PropGradientAux
