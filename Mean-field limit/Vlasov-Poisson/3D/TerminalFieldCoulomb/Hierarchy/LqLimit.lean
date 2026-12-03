import Mathlib
import TerminalFieldCoulomb.Hierarchy.LqTheta

/-!
# `ε → 0` limits of the derivatives of `Θ_ε` and uniform bounds (`hier_smooth_regularity`, the corresponding source passage)

For `q ≥ 2` and `r ≥ 0`: `Θ_ε'(r) → q r^{q-1}` and `Θ_ε''(r) → q(q-1) r^{q-2}` as `ε → 0`, with
explicit formulas and bounds uniform for `ε ∈ (0,1]`, used by the dominated-convergence step.
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Filter Topology

/-- The explicit second derivative of `Θ_ε`. -/
noncomputable def thetaEps2 (q ε r : ℝ) : ℝ :=
  q * (r ^ 2 + ε ^ 2) ^ (q / 2 - 1) + q * (q - 2) * r ^ 2 * (r ^ 2 + ε ^ 2) ^ (q / 2 - 1 - 1)

theorem hasDerivAt_deriv_thetaEps {q ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (deriv (thetaEps q ε)) (thetaEps2 q ε r) r := by
  have h0 : 0 < r ^ 2 + ε ^ 2 := by positivity
  have hf : deriv (thetaEps q ε) = fun r => q * r * (r ^ 2 + ε ^ 2) ^ (q / 2 - 1) :=
    funext fun r => deriv_thetaEps hε r
  rw [hf]
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + ε ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_id r).pow 2).add_const (ε ^ 2)
  have h2 := h1.rpow_const (p := q / 2 - 1) (Or.inl h0.ne')
  have h3 := ((hasDerivAt_id r).const_mul q).mul h2
  refine HasDerivAt.congr_deriv h3 ?_
  simp only [thetaEps2, id]
  ring

theorem deriv_deriv_thetaEps {q ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    deriv (deriv (thetaEps q ε)) r = thetaEps2 q ε r :=
  (hasDerivAt_deriv_thetaEps hε r).deriv

/-- `Θ_ε'(r) → q r^{q-1}` as `ε → 0⁺`, for `r ≥ 0`, `q > 1`. -/
theorem tendsto_deriv_thetaEps {q : ℝ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε => deriv (thetaEps q ε) r) (𝓝[>] 0) (𝓝 (q * r ^ (q - 1))) := by
  have hq1 : 0 < q - 1 := by linarith
  have key : ContinuousAt (fun ε : ℝ => q * r * (r ^ 2 + ε ^ 2) ^ (q / 2 - 1)) 0 := by
    refine continuousAt_const.mul ?_
    exact (((by fun_prop : Continuous fun ε : ℝ => r ^ 2 + ε ^ 2).rpow_const
      fun _ => Or.inr (by linarith)).continuousAt)
  have hval : q * r * (r ^ 2 + (0 : ℝ) ^ 2) ^ (q / 2 - 1) = q * r ^ (q - 1) := by
    rcases hr.eq_or_lt with h | h
    · subst h; simp [Real.zero_rpow hq1.ne']
    · rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr]
      have : ((2 : ℕ) : ℝ) * (q / 2 - 1) = q - 2 := by push_cast; ring
      rw [this, mul_assoc, ← Real.rpow_one_add' hr (by linarith)]
      congr 2; ring
  have := key.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [hval] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (deriv_thetaEps hε r).symm

/-- `Θ_ε''(r) → q(q-1) r^{q-2}` as `ε → 0⁺`, for `r ≥ 0`, `q ≥ 2`. -/
theorem tendsto_deriv_deriv_thetaEps {q : ℝ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε => deriv (deriv (thetaEps q ε)) r) (𝓝[>] 0)
      (𝓝 (q * (q - 1) * r ^ (q - 2))) := by
  have hp1 : 0 ≤ q / 2 - 1 := by linarith
  have key : ContinuousAt (fun ε : ℝ => thetaEps2 q ε r) 0 := by
    rcases hr.eq_or_lt with h | h
    · subst h
      have : (fun ε : ℝ => thetaEps2 q ε 0) = fun ε => q * (ε ^ 2) ^ (q / 2 - 1) := by
        funext ε; simp [thetaEps2]
      rw [this]
      exact continuousAt_const.mul
        (((by fun_prop : Continuous fun ε : ℝ => ε ^ 2).rpow_const
          fun _ => Or.inr hp1).continuousAt)
    · have h0 : ∀ ε : ℝ, r ^ 2 + ε ^ 2 ≠ 0 := fun ε => by positivity
      refine ContinuousAt.add (continuousAt_const.mul ?_) (continuousAt_const.mul ?_)
      · exact ((by fun_prop : Continuous fun ε : ℝ => r ^ 2 + ε ^ 2).rpow_const
          fun ε => Or.inl (h0 ε)).continuousAt
      · exact ((by fun_prop : Continuous fun ε : ℝ => r ^ 2 + ε ^ 2).rpow_const
          fun ε => Or.inl (h0 ε)).continuousAt
  have hval : thetaEps2 q 0 r = q * (q - 1) * r ^ (q - 2) := by
    unfold thetaEps2
    rcases hr.eq_or_lt with h | h
    · subst h
      rcases hq.eq_or_lt with h2 | h2
      · subst h2; norm_num
      · have : 0 < q - 2 := by linarith
        have : 0 < q / 2 - 1 := by linarith
        simp [Real.zero_rpow (by linarith : q - 2 ≠ 0), Real.zero_rpow this.ne']
    · rw [zero_pow two_ne_zero, add_zero]
      have e1 : (r ^ 2) ^ (q / 2 - 1) = r ^ (q - 2) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul h.le]; congr 1; push_cast; ring
      have e2 : (r ^ 2) ^ (q / 2 - 1 - 1) = r ^ (q - 4) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul h.le]; congr 1; push_cast; ring
      have e3 : r ^ 2 * r ^ (q - 4) = r ^ (q - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add h]; congr 1; push_cast; ring
      rw [e1, e2, mul_assoc (q * (q - 2)), e3]
      ring
  have := key.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [hval] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (deriv_deriv_thetaEps hε r).symm

/-- **Bounds uniform in `ε ∈ (0,1]`** for `|r| ≤ R`, `q ≥ 2`: `|Θ_ε|, |Θ_ε'|, |Θ_ε''| ≤ C`. -/
theorem thetaEps_bounds {q : ℝ} (hq : 2 ≤ q) {R : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ, |r| ≤ R →
      |thetaEps q ε r| ≤ C ∧ |deriv (thetaEps q ε) r| ≤ C ∧
        |deriv (deriv (thetaEps q ε)) r| ≤ C := by
  set U : ℝ := R ^ 2 + 1 with hU
  have hU1 : 1 ≤ U := by nlinarith [sq_nonneg R]
  have hU0 : 0 < U := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  refine ⟨U ^ (q / 2) + q * U ^ ((q - 1) / 2) + q * (q - 1) * U ^ (q / 2 - 1), by positivity,
    fun ε hε r hr => ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  have hS0 : 0 < r ^ 2 + ε ^ 2 := by positivity
  have hSU : r ^ 2 + ε ^ 2 ≤ U := by
    have : r ^ 2 ≤ R ^ 2 := by simpa using sq_le_sq' (by linarith [abs_le.1 hr]) (abs_le.1 hr).2
    nlinarith
  set S := r ^ 2 + ε ^ 2 with hS
  have hp : 0 ≤ q / 2 - 1 := by linarith
  have hpos1 : 0 ≤ U ^ (q / 2) := by positivity
  have hpos2 : 0 ≤ q * U ^ ((q - 1) / 2) := by positivity
  have hpos3 : 0 ≤ q * (q - 1) * U ^ (q / 2 - 1) := by
    have : 0 ≤ q - 1 := by linarith
    positivity
  -- Θ_ε
  have hA : |thetaEps q ε r| ≤ U ^ (q / 2) := by
    unfold thetaEps
    have h1 : ε ^ q ≤ S ^ (q / 2) := by
      have : ε ^ q = (ε ^ 2) ^ (q / 2) := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε0.le]; congr 1; push_cast; ring
      rw [this]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg r]) (by linarith)
    have h2 : S ^ (q / 2) ≤ U ^ (q / 2) := Real.rpow_le_rpow hS0.le hSU (by linarith)
    have h3 : 0 ≤ ε ^ q := by positivity
    rw [abs_le]
    constructor <;> linarith [Real.rpow_nonneg hS0.le (q / 2)]
  -- Θ_ε'
  have hB : |deriv (thetaEps q ε) r| ≤ q * U ^ ((q - 1) / 2) := by
    rw [deriv_thetaEps hε0]
    have hr' : |r| ≤ S ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc |r| = Real.sqrt (r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
        _ ≤ Real.sqrt S := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
    have h1 : |q * r * S ^ (q / 2 - 1)| ≤ q * (S ^ ((1 : ℝ) / 2) * S ^ (q / 2 - 1)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ q),
        abs_of_nonneg (Real.rpow_nonneg hS0.le _)]
      calc q * |r| * S ^ (q / 2 - 1) ≤ q * S ^ ((1 : ℝ) / 2) * S ^ (q / 2 - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by linarith))
              (Real.rpow_nonneg hS0.le _)
        _ = _ := by ring
    rw [← Real.rpow_add hS0] at h1
    have e : (1 : ℝ) / 2 + (q / 2 - 1) = (q - 1) / 2 := by ring
    rw [e] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hS0.le hSU (by linarith))
      (by linarith))
  -- Θ_ε''
  have hC : |deriv (deriv (thetaEps q ε)) r| ≤ q * (q - 1) * U ^ (q / 2 - 1) := by
    rw [deriv_deriv_thetaEps hε0]
    unfold thetaEps2
    have hq2 : 0 ≤ q - 2 := by linarith
    have hr2 : r ^ 2 * S ^ (q / 2 - 1 - 1) ≤ S ^ (q / 2 - 1) := by
      have : S ^ (q / 2 - 1) = S * S ^ (q / 2 - 1 - 1) := by
        conv_lhs => rw [show q / 2 - 1 = 1 + (q / 2 - 1 - 1) by ring]
        rw [Real.rpow_add hS0, Real.rpow_one]
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε])
        (Real.rpow_nonneg hS0.le _)
    have hnn : 0 ≤ q * S ^ (q / 2 - 1) + q * (q - 2) * r ^ 2 * S ^ (q / 2 - 1 - 1) := by
      have := Real.rpow_nonneg hS0.le (q / 2 - 1 - 1)
      positivity
    rw [abs_of_nonneg hnn]
    have h1 : q * (q - 2) * r ^ 2 * S ^ (q / 2 - 1 - 1) ≤ q * (q - 2) * S ^ (q / 2 - 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hr2 (by positivity)
    have h2 : S ^ (q / 2 - 1) ≤ U ^ (q / 2 - 1) := Real.rpow_le_rpow hS0.le hSU hp
    have h3 : q * S ^ (q / 2 - 1) + q * (q - 2) * S ^ (q / 2 - 1) =
        q * (q - 1) * S ^ (q / 2 - 1) := by ring
    calc _ ≤ q * S ^ (q / 2 - 1) + q * (q - 2) * S ^ (q / 2 - 1) := by linarith
      _ = q * (q - 1) * S ^ (q / 2 - 1) := h3
      _ ≤ q * (q - 1) * U ^ (q / 2 - 1) :=
          mul_le_mul_of_nonneg_left h2 (by nlinarith)
  refine ⟨hA.trans ?_, hB.trans ?_, hC.trans ?_⟩ <;> linarith

open MeasureTheory in
/-- **`ε → 0` at fixed compact cut-off** (dominated convergence): for continuous `χ` with compact
support and continuous `F ≥ 0` on `tsupport χ`,
`∫ χ Θ_ε(F) → ∫ χ F^q` as `ε → 0⁺` (`q ≥ 2`). -/
theorem tendsto_integral_chi_thetaEps {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {χ F : X → ℝ} {q : ℝ} (hq : 2 ≤ q)
    (hχ : Continuous χ) (hχi : Integrable χ μ)
    (hF : Continuous F) (hF0 : ∀ z ∈ tsupport χ, 0 ≤ F z) {R : ℝ}
    (hFR : ∀ z ∈ tsupport χ, |F z| ≤ R) :
    Tendsto (fun ε : ℝ => ∫ z, χ z * thetaEps q ε (F z) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ z, χ z * F z ^ q ∂μ)) := by
  obtain ⟨C, hC0, hC⟩ := thetaEps_bounds (q := q) (R := R) hq
  refine tendsto_integral_filter_of_dominated_convergence (fun z => |χ z| * C) ?_ ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    exact (hχ.mul ((contDiff_thetaEps hε.1 0).continuous.comp hF)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hz : z ∈ tsupport χ
    · exact mul_le_mul_of_nonneg_left (hC ε ⟨hε.1, hε.2.le⟩ (F z) (hFR z hz)).1 (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hz]; simp
  · exact (hχi.abs.mul_const C)
  · refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · exact (tendsto_thetaEps (by linarith) (hF0 z hz)).mono_left nhdsWithin_le_nhds |>.const_mul (χ z)
    · rw [image_eq_zero_of_notMem_tsupport hz]; simp

end TerminalFieldCoulomb.Hierarchy
