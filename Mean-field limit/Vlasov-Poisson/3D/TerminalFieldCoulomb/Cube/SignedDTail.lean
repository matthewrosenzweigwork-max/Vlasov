import Mathlib
import TerminalFieldCoulomb.Cube.SignedDUniform
import TerminalFieldCoulomb.Cube.OccupationEnergyEvent

/-!
# The far-field tail of `D_t` (for `cube_volterra`, the corresponding source passage--the corresponding source passage)

Source (the corresponding source passage--the corresponding source passage): "For `|x| > R_N` the supports of the actual positions and the compactly
supported deterministic density on `𝓔_N` yield `|D_t(x)| ≤ C |x|⁻²`.  Its `L^p` norm there is at
most `C R_N^{-2+3/p}`.  For large `N`, `p ≥ 6`, this is `O(N⁻³)`."

The crude explicit bound `norm_cubeSignedD_le_explicit` carries a factor `(2(R+1)/min a 1)²`
(of size `N a⁻²`).  It is **not** used here: beyond `2R₀` (`R₀` bounding the positions and the
support of `ρ`) one has `‖y - w‖ ≥ ‖y‖/2` and `‖K_a(z)‖ ≤ C ‖z‖⁻²` (from
`exists_bound_kernelSmooth_zero`), so the pointwise decay `|D(y)| ≤ 4 C (1 + ∫|ρ|) |y|⁻²` has
no `a`-dependence, exactly as in the source.

* `norm_cubeSignedD_le_far`: pointwise far-field bound, `C` depending on `φ` only;
* `eLpNorm_radial_tail_le`: `‖1_{|y|>R} |y|⁻²‖_p ≤ max 1 κ · R^{-2+3/p}` for `p ≥ 2`,
  `κ = 3 |B₁|`;
* `eLpNorm_tail_cubeSignedD_le`: `‖1_{B_Rᶜ} D‖_p ≤ c (1 + ∫|ρ|) R^{-2+3/p}` for `R ≥ 2 R₀`,
  `c` depending on `φ` only (uniform in `a`, `N`, `p ≥ 2`);
* `rpow_sq_neg_two_add_le`: `(N²)^{-2+3/p} ≤ N⁻³` for `p ≥ 6`;
* `eventually_two_mul_max_le_sq`: `2 max(A √N, B, 0) ≤ N²` eventually;
* `eLpNorm_tail_cubeSignedD_event_le`: on `𝓔_N` (`occEnergyEvent`), for every `t ∈ [0,T]`,
  `p ≥ 6`, eventually in `N`, `‖1_{B_{N²}ᶜ} D_t‖_p ≤ c N⁻³`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy

variable {φ : Space → ℝ}

/-- **Far-field decay of `D`** with no dependence on `a`: for `‖y‖ ≥ 2 R₀`, `‖y‖ > 0`, with
`R₀ ≥ 0` bounding the positions and the support of `ρ`,
`‖D(y)‖ ≤ 4 C (1 + ∫|ρ|) (‖y‖²)⁻¹`, `C` depending only on `φ`. -/
theorem norm_cubeSignedD_le_far (hφ : IsRadialMollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ (N : ℕ) (x : Existence.Cfg N) (ρ : Space → ℝ),
      Integrable ρ → ∀ R₀ : ℝ, 0 ≤ R₀ → (∀ j, ‖x j‖ ≤ R₀) → (∀ w, ρ w ≠ 0 → ‖w‖ ≤ R₀) →
      ∀ y : Space, 2 * R₀ ≤ ‖y‖ → 0 < ‖y‖ →
      ‖cubeSignedD φ a N x ρ y‖ ≤ C * (1 + ∫ w, ‖ρ w‖) * (‖y‖ ^ 2)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_bound_kernelSmooth_zero
  refine ⟨4 * C, by positivity, fun a ha N x ρ hρ R₀ hR0 hxR hρR y hy2 hy0 => ?_⟩
  have hK : ∀ w : Space, ‖w‖ ≤ R₀ →
      ‖kernelSmooth φ a (y - w)‖ ≤ 4 * C * (‖y‖ ^ 2)⁻¹ := fun w hw => by
    refine (hC a ha (y - w)).trans ?_
    have h1 : ‖y‖ / 2 ≤ ‖y - w‖ := by
      have : ‖y‖ ≤ ‖y - w‖ + ‖w‖ := by
        calc ‖y‖ = ‖(y - w) + w‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith
    have h2 : (‖y‖ / 2) ^ 2 ≤ (max ‖y - w‖ a) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h1.trans (le_max_left _ _)) 2
    have h3 : ((max ‖y - w‖ a) ^ 2)⁻¹ ≤ ((‖y‖ / 2) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) h2
    calc C * ((max ‖y - w‖ a) ^ 2)⁻¹ ≤ C * ((‖y‖ / 2) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left h3 hC0
      _ = 4 * C * (‖y‖ ^ 2)⁻¹ := by
          rw [div_pow, inv_div]; field_simp; norm_num
  set B : ℝ := 4 * C * (‖y‖ ^ 2)⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : ‖empSmoothField φ a N x y‖ ≤ B := by
    unfold empSmoothField
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (N : ℝ)⁻¹ * ‖∑ j, kernelSmooth φ a (y - x j)‖
        ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, B :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => hK (x j) (hxR j))) (by positivity)
      _ = ((N : ℝ)⁻¹ * N) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 1 * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB0
          rcases Nat.eq_zero_or_pos N with h | h
          · simp [h]
          · rw [inv_mul_cancel₀ (by positivity)]
      _ = B := one_mul _
  have h2 : ‖∫ w, ρ w • kernelSmooth φ a (y - w)‖ ≤ (∫ w, ‖ρ w‖) * B := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hρ.norm.mul_const _)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_smul]
    by_cases hw : ρ w = 0
    · simp [hw]
    · exact mul_le_mul_of_nonneg_left (hK w (hρR w hw)) (norm_nonneg _)
  unfold cubeSignedD
  calc _ ≤ ‖empSmoothField φ a N x y‖ + ‖∫ w, ρ w • kernelSmooth φ a (y - w)‖ := norm_sub_le _ _
    _ ≤ B + (∫ w, ‖ρ w‖) * B := add_le_add h1 h2
    _ = _ := by rw [hB]; ring

/-- The radial function `1_{|y| > R} |y|⁻²` is in `L^p`, with
`‖·‖_p ≤ max 1 κ · R^{-2+3/p}`, `κ = 3 |B₁|`, for `p ≥ 2` and `R > 0`. -/
theorem eLpNorm_radial_tail_le {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p) :
    eLpNorm ((closedBall (0 : Space) R)ᶜ.indicator fun y : Space => (‖y‖ ^ 2)⁻¹)
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (max 1 (3 * (volume : Measure Space).real (ball (0 : Space) 1)) *
        R ^ (-2 + 3 / p)) := by
  have hp0 : 0 < p := by linarith
  set κ : ℝ := 3 * (volume : Measure Space).real (ball (0 : Space) 1) with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  -- the radial profile
  set F : ℝ → ℝ := (Ioi R).indicator (fun r : ℝ => r ^ (-(2 * p))) with hF
  have hg : ∀ y : Space, ‖(closedBall (0 : Space) R)ᶜ.indicator (fun y : Space => (‖y‖ ^ 2)⁻¹) y‖ₑ ^
      p = ENNReal.ofReal (F ‖y‖) := by
    intro y
    by_cases hy : R < ‖y‖
    · have hy' : y ∈ (closedBall (0 : Space) R)ᶜ := by simpa [mem_closedBall] using hy
      have hr : 0 < ‖y‖ := hR.trans hy
      rw [indicator_of_mem hy', hF, indicator_of_mem (show ‖y‖ ∈ Ioi R from hy)]
      rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_mul hr.le]
      push_cast
      ring_nf
    · have hy' : y ∉ (closedBall (0 : Space) R)ᶜ := by simpa [mem_closedBall] using hy
      rw [indicator_of_notMem hy', hF, indicator_of_notMem (show ‖y‖ ∉ Ioi R from hy)]
      simp [hp0]
  have hF0 : ∀ r, 0 ≤ F r := fun r => by
    rw [hF]; exact indicator_nonneg (fun r hr => Real.rpow_nonneg (hR.trans hr).le _) r
  have hFint : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ Space - 1) • F y) (Ioi 0) := by
    have hdim : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
    rw [hdim]
    have h1 : IntegrableOn (fun y : ℝ => y ^ (-(2 * p - 2))) (Ioi R) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hR
    have h2 : (fun y : ℝ => y ^ (3 - 1) • F y) =
        (Ioi R).indicator (fun y : ℝ => y ^ (-(2 * p - 2))) := by
      funext y
      by_cases hy : R < y
      · have hy0 : 0 < y := hR.trans hy
        rw [hF, indicator_of_mem (show y ∈ Ioi R from hy), indicator_of_mem (show y ∈ Ioi R from hy),
          smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy0]
        norm_num; ring_nf
      · simp [hF, indicator_of_notMem (show y ∉ Ioi R from hy)]
    rw [h2]
    exact (integrable_indicator_iff measurableSet_Ioi).2 h1 |>.integrableOn
  have hint : Integrable (fun y : Space => F ‖y‖) volume :=
    (integrable_fun_norm_addHaar (volume : Measure Space)).2 hFint
  have hval : ∫ y : Space, F ‖y‖ = κ * (R ^ (3 - 2 * p) / (2 * p - 3)) := by
    rw [integral_fun_norm_addHaar (volume : Measure Space) F]
    have hdim : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
    rw [hdim]
    have h2 : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • F y = ∫ y in Ioi R, y ^ (-(2 * p - 2)) := by
      have : ∀ y : ℝ, y ^ (3 - 1) • F y = (Ioi R).indicator (fun y : ℝ => y ^ (-(2 * p - 2))) y := by
        intro y
        by_cases hy : R < y
        · have hy0 : 0 < y := hR.trans hy
          rw [hF, indicator_of_mem (show y ∈ Ioi R from hy),
            indicator_of_mem (show y ∈ Ioi R from hy),
            smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy0]
          norm_num; ring_nf
        · simp [hF, indicator_of_notMem (show y ∉ Ioi R from hy)]
      simp_rw [this]
      rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hR.le]
    rw [h2, integral_Ioi_rpow_of_lt (by linarith) hR]
    simp only [nsmul_eq_mul, smul_eq_mul]
    have : -(2 * p - 2) + 1 = -(2 * p - 3) := by ring
    rw [this, Real.rpow_neg hR.le, hκ]
    have hne : (2 * p - 3) ≠ 0 := by intro h; linarith
    rw [show (3 - 2 * p) = -(2 * p - 3) by ring, Real.rpow_neg hR.le]
    field_simp
    push_cast
    ring
  have hlin : ∫⁻ y : Space, ‖(closedBall (0 : Space) R)ᶜ.indicator
      (fun y : Space => (‖y‖ ^ 2)⁻¹) y‖ₑ ^ p = ENNReal.ofReal (κ * (R ^ (3 - 2 * p) / (2 * p - 3))) := by
    simp_rw [hg]
    rw [← hval, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun y => hF0 _)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le, hlin]
  -- numerics
  have hden : 1 ≤ 2 * p - 3 := by linarith
  have hRp : 0 < R ^ (3 - 2 * p) := Real.rpow_pos_of_pos hR _
  have hle : κ * (R ^ (3 - 2 * p) / (2 * p - 3)) ≤ max 1 κ * R ^ (3 - 2 * p) := by
    calc κ * (R ^ (3 - 2 * p) / (2 * p - 3)) ≤ κ * R ^ (3 - 2 * p) := by
          refine mul_le_mul_of_nonneg_left ?_ hκ0
          exact div_le_self hRp.le hden
      _ ≤ max 1 κ * R ^ (3 - 2 * p) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hRp.le
  have hnn : 0 ≤ κ * (R ^ (3 - 2 * p) / (2 * p - 3)) := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm1 : 1 ≤ max 1 κ := le_max_left _ _
  calc (κ * (R ^ (3 - 2 * p) / (2 * p - 3))) ^ (1 / p)
      ≤ (max 1 κ * R ^ (3 - 2 * p)) ^ (1 / p) := Real.rpow_le_rpow hnn hle (by positivity)
    _ = max 1 κ ^ (1 / p) * R ^ ((3 - 2 * p) * (1 / p)) := by
        rw [Real.mul_rpow (by positivity) hRp.le, ← Real.rpow_mul hR.le]
    _ ≤ max 1 κ * R ^ (-2 + 3 / p) := by
        refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by positivity)
        · calc max 1 κ ^ (1 / p) ≤ max 1 κ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hm1 (by
                rw [div_le_one hp0]; linarith)
            _ = max 1 κ := Real.rpow_one _
        · congr 1; field_simp; ring
  · exact (Measurable.indicator (by fun_prop) measurableSet_closedBall.compl).aestronglyMeasurable

/-- **The far-field tail of `D`**: with `c` depending only on `φ` (uniform in `a > 0`, `N`,
`p ≥ 2`, the positions, `ρ`), whenever `R₀ ≥ 0` bounds the positions and the support of `ρ` and
`R ≥ 2 R₀`, `R > 0`:
`‖1_{B_Rᶜ} D‖_p ≤ c (1 + ∫|ρ|) R^{-2+3/p}`. -/
theorem eLpNorm_tail_cubeSignedD_le (hφ : IsRadialMollifier φ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : ℝ, 0 < a → ∀ (N : ℕ) (x : Existence.Cfg N) (ρ : Space → ℝ),
      Integrable ρ → ∀ R₀ : ℝ, 0 ≤ R₀ → (∀ j, ‖x j‖ ≤ R₀) → (∀ w, ρ w ≠ 0 → ‖w‖ ≤ R₀) →
      ∀ R : ℝ, 0 < R → 2 * R₀ ≤ R → ∀ p : ℝ, 2 ≤ p →
      eLpNorm ((closedBall (0 : Space) R)ᶜ.indicator (cubeSignedD φ a N x ρ))
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (c * (1 + ∫ w, ‖ρ w‖) * R ^ (-2 + 3 / p)) := by
  obtain ⟨C, hC0, hC⟩ := norm_cubeSignedD_le_far hφ
  set κm : ℝ := max 1 (3 * (volume : Measure Space).real (ball (0 : Space) 1)) with hκm
  have hκ0 : 0 ≤ κm := (zero_le_one.trans (le_max_left _ _))
  refine ⟨C * κm, mul_nonneg hC0 hκ0, fun a ha N x ρ hρ R₀ hR0 hxR hρR R hR hRR p hp => ?_⟩
  set m : ℝ := ∫ w, ‖ρ w‖ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have hcont := continuous_cubeSignedD hφ ha N x hρ
  have hmeas : AEStronglyMeasurable ((closedBall (0 : Space) R)ᶜ.indicator
      (cubeSignedD φ a N x ρ)) volume :=
    (hcont.aestronglyMeasurable).indicator (measurableSet_closedBall.compl)
  have hpt : ∀ᵐ y : Space ∂volume, ‖(closedBall (0 : Space) R)ᶜ.indicator
      (cubeSignedD φ a N x ρ) y‖ ≤ (C * (1 + m)) *
        ‖(closedBall (0 : Space) R)ᶜ.indicator (fun y : Space => (‖y‖ ^ 2)⁻¹) y‖ := by
    refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ (closedBall (0 : Space) R)ᶜ
    · have hy' : R < ‖y‖ := by simpa [mem_closedBall] using hy
      rw [indicator_of_mem hy, indicator_of_mem hy, Real.norm_of_nonneg (by positivity)]
      exact hC a ha N x ρ hρ R₀ hR0 hxR hρR y (hRR.trans hy'.le) (hR.trans hy')
    · simp [indicator_of_notMem hy]
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hpt (ENNReal.ofReal p)
  refine h1.trans ?_
  have h2 := eLpNorm_radial_tail_le hR hp
  have hc0 : 0 ≤ C * (1 + m) := by positivity
  calc ENNReal.ofReal (C * (1 + m)) * eLpNorm ((closedBall (0 : Space) R)ᶜ.indicator
        fun y : Space => (‖y‖ ^ 2)⁻¹) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (C * (1 + m)) * ENNReal.ofReal (κm * R ^ (-2 + 3 / p)) :=
        mul_le_mul_right h2 _
    _ = ENNReal.ofReal (C * (1 + m) * (κm * R ^ (-2 + 3 / p))) :=
        (ENNReal.ofReal_mul hc0).symm
    _ = _ := by congr 1; ring

/-- `(N²)^{-2+3/p} ≤ N⁻³` for `N ≥ 1`, `p ≥ 6`. -/
theorem rpow_sq_neg_two_add_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 6 ≤ p) :
    (((N : ℝ) ^ 2) ^ (-2 + 3 / p)) ≤ ((N : ℝ) ^ 3)⁻¹ := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp0 : 0 < p := by linarith
  have hexp : -2 + 3 / p ≤ -(3 / 2 : ℝ) := by
    have : 3 / p ≤ 1 / 2 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
    linarith
  calc ((N : ℝ) ^ 2) ^ (-2 + 3 / p) ≤ ((N : ℝ) ^ 2) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hN1) hexp
    _ = ((N : ℝ) ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast,
          ← Real.rpow_neg (by linarith)]
        norm_num

/-- Eventually `2 · max (max (A √N) B) 0 ≤ N²`. -/
theorem eventually_two_mul_max_le_sq (A B : ℝ) :
    ∀ᶠ N : ℕ in atTop, 2 * max (max (A * Real.sqrt N) B) 0 ≤ ((N : ℝ) ^ 2) := by
  filter_upwards [eventually_ge_atTop (max ⌈2 * A⌉₊ ⌈2 * B⌉₊), eventually_ge_atTop 1] with N hN hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hA : 2 * A ≤ N := by
    have : ⌈2 * A⌉₊ ≤ N := (le_max_left _ _).trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hB : 2 * B ≤ N := by
    have : ⌈2 * B⌉₊ ≤ N := (le_max_right _ _).trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hsq : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h1 : 2 * (A * Real.sqrt N) ≤ (N : ℝ) ^ 2 := by
    rcases le_or_gt A 0 with hA0 | hA0
    · nlinarith [mul_nonneg (neg_nonneg.2 hA0) hs0]
    · calc 2 * (A * Real.sqrt N) = (2 * A) * Real.sqrt N := by ring
        _ ≤ N * N := mul_le_mul hA hsq hs0 (by positivity)
        _ = (N : ℝ) ^ 2 := by ring
  have h2 : 2 * B ≤ (N : ℝ) ^ 2 := hB.trans hNN
  have h3 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have : max (max (A * Real.sqrt N) B) 0 ≤ (N : ℝ) ^ 2 / 2 :=
    max_le (max_le (by linarith) (by linarith)) (by linarith)
  linarith

/-- **Far-field tail on `𝓔_N`** (the corresponding source passage--the corresponding source passage).  Let `f` be the `C¹` Vlasov--Poisson solution with
locally bounded support, `φ` a radial mollifier, `T`, `CT` given.  There is `c ≥ 0` (depending on
`φ`, `f`, `T`) such that, eventually in `N`, for every `a > 0`, every sample `ω` in
`occEnergyEvent N T CT Y`, every `t ∈ [0,T]` and every `p ≥ 6`,
`‖1_{B_{N²}ᶜ} D_t‖_p ≤ c N⁻³` with `D_t = cubeSignedD φ a N (X t) (ρ_t)`, `X t = (Y t ω).1`.
The constant is uniform in `a`, `p`, `t`, `ω` (the pointwise decay has no `a`-dependence). -/
theorem eLpNorm_tail_cubeSignedD_event_le {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (hφ : IsRadialMollifier φ) (T CT : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ℝ, 0 < a → ∀ {Ω : Type*} (Y : ℝ → Ω → Existence.PS N)
      (ω : Ω), ω ∈ occEnergyEvent N T CT Y → ∀ t ∈ Icc 0 T, ∀ p : ℝ, 6 ≤ p →
      eLpNorm ((closedBall (0 : Space) ((N : ℝ) ^ 2))ᶜ.indicator
          (cubeSignedD φ a N (Y t ω).1 (spatialDensity f t)))
          (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (c * ((N : ℝ) ^ 3)⁻¹) := by
  obtain ⟨c₀, hc₀, hc⟩ := eLpNorm_tail_cubeSignedD_le hφ
  obtain ⟨Rf, m, hRf0, hρ⟩ := integral_norm_spatialDensity_le_unif hf hfs T
  refine ⟨c₀ * (1 + max m 0), by positivity, ?_⟩
  filter_upwards [eventually_two_mul_max_le_sq CT Rf, eventually_ge_atTop 1] with N hN hN1
  intro a ha Ω Y ω hω t ht p hp
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set R₀ : ℝ := max (max (CT * Real.sqrt N) Rf) 0 with hR₀
  have hR00 : 0 ≤ R₀ := le_max_right _ _
  have hxR : ∀ j, ‖(Y t ω).1 j‖ ≤ R₀ := fun j => by
    have h := hω t ht j
    have : ‖(Y t ω).1 j‖ ≤ CT * Real.sqrt N :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) h
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hρR : ∀ w, spatialDensity f t w ≠ 0 → ‖w‖ ≤ R₀ := fun w hw =>
    (((hρ t ht).1 w hw)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hρi := integrable_spatialDensity_of_vp hf hfs ht
  have hRpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have h1 := hc a ha N (Y t ω).1 _ hρi R₀ hR00 hxR hρR ((N : ℝ) ^ 2) hRpos hN p (by linarith)
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hm' : (1 + ∫ w, ‖spatialDensity f t w‖) ≤ 1 + max m 0 := by
    linarith [(hρ t ht).2, le_max_left m 0]
  have hrp := rpow_sq_neg_two_add_le hN1 hp
  have hrp0 : 0 ≤ ((N : ℝ) ^ 2) ^ (-2 + 3 / p) := by positivity
  calc c₀ * (1 + ∫ w, ‖spatialDensity f t w‖) * ((N : ℝ) ^ 2) ^ (-2 + 3 / p)
      ≤ c₀ * (1 + max m 0) * ((N : ℝ) ^ 2) ^ (-2 + 3 / p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hc₀) hrp0
    _ ≤ c₀ * (1 + max m 0) * ((N : ℝ) ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_left hrp (by positivity)

end TerminalFieldCoulomb.Cube
