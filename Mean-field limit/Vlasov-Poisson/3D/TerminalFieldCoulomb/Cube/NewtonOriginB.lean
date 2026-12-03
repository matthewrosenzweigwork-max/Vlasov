import Mathlib
import TerminalFieldCoulomb.Cube.NewtonOriginMain

/-!
# `newton_fundamental_solution`, clause (b): the part of the test function vanishing at the origin
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

theorem lip_of_C1c {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (h0 : ψ 0 = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |ψ x| ≤ L * ‖x‖ := by
  have hdψ : Continuous (fun x => fderiv ℝ ψ x) := hψ.continuous_fderiv one_ne_zero
  have hdc : HasCompactSupport (fun x => fderiv ℝ ψ x) := hc.fderiv (𝕜 := ℝ)
  obtain ⟨D, hD⟩ := hdψ.norm.bounded_above_of_compact_support hdc.norm
  refine ⟨max D 0, le_max_right _ _, fun x => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ψ) (s := univ)
    (C := max D 0) (fun y _ => hψ.differentiable one_ne_zero y)
    (fun y _ => by have := hD y; rw [norm_norm] at this; exact this.trans (le_max_left _ _)) convex_univ (mem_univ 0) (mem_univ x)
  simpa [h0] using this

theorem abs_dKc_le (v w : Space) {x : Space} (hx : x ≠ 0) :
    |dKc v w x| ≤ 4 * ‖v‖ * ‖w‖ * (‖x‖ ^ 3)⁻¹ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : |⟪v, w⟫| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
  have h2 : |⟪x, v⟫ * ⟪x, w⟫| ≤ ‖x‖ ^ 2 * (‖v‖ * ‖w‖) := by
    rw [abs_mul]
    calc |⟪x, v⟫| * |⟪x, w⟫| ≤ (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) :=
          mul_le_mul (abs_real_inner_le_norm x v) (abs_real_inner_le_norm x w) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  unfold dKc
  have e5 : (‖x‖ ^ 5)⁻¹ = (‖x‖ ^ 3)⁻¹ * (‖x‖ ^ 2)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have h3 : 0 ≤ (‖x‖ ^ 3)⁻¹ := by positivity
  calc |⟪v, w⟫ * (‖x‖ ^ 3)⁻¹ - 3 * (⟪x, v⟫ * ⟪x, w⟫) * (‖x‖ ^ 5)⁻¹|
      ≤ |⟪v, w⟫| * (‖x‖ ^ 3)⁻¹ + 3 * |⟪x, v⟫ * ⟪x, w⟫| * (‖x‖ ^ 5)⁻¹ := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg (by positivity : (0:ℝ) ≤ (‖x‖ ^ 5)⁻¹)]
        norm_num
    _ ≤ ‖v‖ * ‖w‖ * (‖x‖ ^ 3)⁻¹ + 3 * (‖x‖ ^ 2 * (‖v‖ * ‖w‖)) * (‖x‖ ^ 5)⁻¹ := by
        gcongr
    _ = 4 * ‖v‖ * ‖w‖ * (‖x‖ ^ 3)⁻¹ := by
        rw [e5]; field_simp; ring

theorem abs_Kc_le (w : Space) (x : Space) : |Kc w x| ≤ ‖w‖ * (‖x‖ ^ 2)⁻¹ := by
  unfold Kc
  calc |⟪w, coulombForce x⟫| ≤ ‖w‖ * ‖coulombForce x‖ := abs_real_inner_le_norm _ _
    _ = ‖w‖ * (‖x‖ ^ 2)⁻¹ := by rw [Potential.norm_coulombForce]

/-- A continuous compactly supported function equal to `L` on the support radius. -/
theorem exists_flat_bump {ψ : Space → ℝ} (hc : HasCompactSupport ψ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ g : Space → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      ∀ x, ψ x ≠ 0 → g x = L := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Space)
  have hR1 : 0 < max R 0 + 1 := by positivity
  refine ⟨fun y => L * (1 - thC (max R 0 + 1) y), ?_, ?_, fun x => ?_, fun x hx => ?_⟩
  · exact continuous_const.mul (continuous_const.sub (contDiff_thC hR1).continuous)
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) (2 * (max R 0 + 1))) (fun y hy => ?_)
    have : 2 * (max R 0 + 1) ≤ ‖y‖ := by
      by_contra h; exact hy (by simpa using (not_le.mp h).le)
    simp [thC_of_ge hR1 this]
  · exact mul_nonneg hL (by linarith [sC_le_one (‖x‖ / (max R 0 + 1)), show thC (max R 0 + 1) x ≤ 1 from sC_le_one _])
  · have hxs : x ∈ tsupport ψ := subset_tsupport _ hx
    have := mem_closedBall_zero_iff.mp (hR hxs)
    simp [thC_of_le hR1 (this.trans (by linarith [le_max_left R 0]))]

theorem exists_dom_dKc {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (h0 : ψ 0 = 0)
    (v w : Space) :
    ∃ Φ : Space → ℝ, Integrable Φ ∧ ∀ x, ‖dKc v w x * ψ x‖ ≤ Φ x := by
  obtain ⟨L, hL, hLip⟩ := lip_of_C1c hψ hc h0
  obtain ⟨g, hg, hgc, hg0, hgL⟩ := exists_flat_bump hc hL
  refine ⟨fun y => 4 * ‖v‖ * ‖w‖ * ((‖0 - y‖ ^ 2)⁻¹ * g y), ?_, fun x => ?_⟩
  · exact (integrable_inv_pow_mul (k := 2) (by norm_num) hg hgc 0).const_mul _
  · beta_reduce
    by_cases hx : x = 0
    · subst hx; simp [h0]
    · by_cases hψx : ψ x = 0
      · have : ‖dKc v w x * ψ x‖ = 0 := by simp [hψx]
        rw [this]
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hg0 x))
      · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [hgL x hψx, zero_sub, norm_neg, Real.norm_eq_abs, abs_mul]
        have h1 := abs_dKc_le v w hx
        have h2 := hLip x
        calc |dKc v w x| * |ψ x| ≤ (4 * ‖v‖ * ‖w‖ * (‖x‖ ^ 3)⁻¹) * (L * ‖x‖) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = 4 * ‖v‖ * ‖w‖ * ((‖x‖ ^ 2)⁻¹ * L) := by field_simp

theorem measurable_dKc (v w : Space) : Measurable (dKc v w) := by
  unfold dKc; fun_prop

theorem tendsto_pv_C1c {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (h0 : ψ 0 = 0) (v w : Space) :
    Tendsto (fun ε : ℝ => ∫ x in {x : Space | ε < ‖x‖}, dKc v w x * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, dKc v w x * ψ x)) := by
  obtain ⟨Φ, hΦ, hbd⟩ := exists_dom_dKc hψ hc h0 v w
  have hmeas : Measurable (fun x => dKc v w x * ψ x) :=
    (measurable_dKc v w).mul hψ.continuous.measurable
  have hset : ∀ ε : ℝ, MeasurableSet {x : Space | ε < ‖x‖} :=
    fun ε => measurableSet_lt measurable_const measurable_norm
  simp only [← integral_indicator (hset _)]
  refine tendsto_integral_filter_of_dominated_convergence Φ
    (Eventually.of_forall fun ε => (hmeas.indicator (hset ε)).aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall fun x =>
      (norm_indicator_le_norm_self _ _).trans (hbd x)) hΦ ?_
  have : ∀ᵐ x : Space, x ≠ 0 := by
    simpa using Measure.ae_ne (volume : Measure Space) (0 : Space)
  filter_upwards [this] with x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx0] with ε hε
  rw [Set.indicator_of_mem (by simpa using hε.2)]

theorem T2_pointwise {ψ : Space → ℝ} {L M : ℝ} (hL : ∀ x, |ψ x| ≤ L * ‖x‖) (hL0 : 0 ≤ L)
    (hM0 : 0 ≤ M) (hM : ∀ r, |deriv sC r| ≤ M) (h0 : ψ 0 = 0) (v w : Space) {ε : ℝ} (hε : 0 < ε)
    (x : Space) :
    ‖Kc w x * (ψ x * fderiv ℝ (thC ε) x v)‖ ≤
      Set.indicator (closedBall (0 : Space) (2 * ε)) (fun _ => ‖w‖ * L * M * ‖v‖ / ε ^ 2) x := by
  have hK0 : 0 ≤ ‖w‖ * L * M * ‖v‖ / ε ^ 2 := by positivity
  by_cases hx : x = 0
  · subst hx; simp only [h0, zero_mul, mul_zero, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hK0) _
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [fderiv_thC_apply hε hx]
  by_cases hs : deriv sC (‖x‖ / ε) = 0
  · rw [hs]; simp only [zero_div, zero_mul, mul_zero, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hK0) x
  · have h12 : ε ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ε := by
      by_contra hcon
      apply hs
      apply deriv_sC_eq_zero
      by_cases h1 : ‖x‖ < ε
      · left; rwa [div_lt_one hε]
      · right
        have : 2 * ε < ‖x‖ := by
          by_contra h2; exact hcon ⟨not_lt.mp h1, not_lt.mp h2⟩
        rwa [lt_div_iff₀ hε]
    rw [Set.indicator_of_mem (by simpa using h12.2)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := abs_Kc_le w x
    have h2 := hL x
    have h3 : |deriv sC (‖x‖ / ε) / ε * ‖x‖⁻¹ * ⟪x, v⟫| ≤ M / ε * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hε, abs_inv, abs_of_pos hx0]
      calc |deriv sC (‖x‖ / ε)| / ε * ‖x‖⁻¹ * |⟪x, v⟫| ≤ M / ε * ‖x‖⁻¹ * (‖x‖ * ‖v‖) := by
            gcongr
            · exact hM _
            · exact abs_real_inner_le_norm x v
        _ = M / ε * ‖v‖ := by field_simp
    calc |Kc w x| * (|ψ x| * |deriv sC (‖x‖ / ε) / ε * ‖x‖⁻¹ * ⟪x, v⟫|)
        ≤ (‖w‖ * (‖x‖ ^ 2)⁻¹) * ((L * ‖x‖) * (M / ε * ‖v‖)) := by gcongr
      _ = ‖w‖ * L * M * ‖v‖ / (ε * ‖x‖) := by field_simp
      _ ≤ ‖w‖ * L * M * ‖v‖ / ε ^ 2 := by
          have : ε ^ 2 ≤ ε * ‖x‖ := by nlinarith [h12.1]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) this

theorem T2_bound {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (h0 : ψ 0 = 0)
    (v w : Space) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      ‖∫ x, Kc w x * (ψ x * fderiv ℝ (thC ε) x v)‖ ≤ K * ε := by
  obtain ⟨L, hL0, hL⟩ := lip_of_C1c hψ hc h0
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_sC
  refine ⟨‖w‖ * L * M * ‖v‖ * (32 * Real.pi / 3), by positivity, fun ε hε => ?_⟩
  have hint : Integrable (Set.indicator (closedBall (0 : Space) (2 * ε))
      (fun _ => ‖w‖ * L * M * ‖v‖ / ε ^ 2)) :=
    (integrableOn_const (isCompact_closedBall (0 : Space) (2 * ε)).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun x =>
    T2_pointwise hL hL0 hM0 hM h0 v w hε x)).trans ?_
  rw [integral_indicator_const _ measurableSet_closedBall, Measure.real,
    EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  have : (2 * ε) ^ 3 * (Real.pi * 4 / 3) * (‖w‖ * L * M * ‖v‖ / ε ^ 2) =
      ‖w‖ * L * M * ‖v‖ * (32 * Real.pi / 3) * ε := by field_simp; ring
  rw [this]

end TerminalFieldCoulomb.Cube
