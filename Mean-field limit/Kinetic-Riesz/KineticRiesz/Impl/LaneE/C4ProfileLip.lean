module

public import KineticRiesz.Impl.LaneE.C4Profile
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# th:main approximation chain, C4.5 (rest): uniform Lipschitz bound and convergence of the profiles

Source l.5484-5508. `φ_m(u) = χ(m u) / m` with `χ(t) = t · e^{-1/b(t)}`, so one Lipschitz constant for `χ`
serves every `φ_m`, `m > 0` (`phi_lipschitz`). For `u ≥ 0`, `φ_m(u) → u` as `m → ∞` (`tendsto_phi`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open Set Filter Topology
open scoped NNReal

/-- `χ(t) = t · e^{-1/b(t)}`, so that `φ_m(u) = χ(m u) / m`. -/
noncomputable def chi (t : ℝ) : ℝ := t * expNegInvGlue (bfun t)

theorem contDiff_chi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) chi :=
  contDiff_id.mul (expNegInvGlue.contDiff.comp contDiff_bfun)

theorem phi_eq_chi {m : ℝ} (hm : m ≠ 0) (u : ℝ) : phi m u = chi (m * u) / m := by
  unfold phi chi
  field_simp

theorem chi_eq_of_two_le {t : ℝ} (ht : 2 ≤ t) : chi t = t * Real.exp (-t⁻¹) := by
  unfold chi
  rw [bfun_eq_self ht, expNegInvGlue, ite_eq_right (not_le.2 (by linarith))]

theorem chi_eq_zero {t : ℝ} (ht : t ≤ 1) : chi t = 0 := by
  unfold chi
  rw [bfun_eq_zero ht, expNegInvGlue.zero, mul_zero]

theorem deriv_chi_of_lt_one {t : ℝ} (ht : t < 1) : deriv chi t = 0 := by
  have hev : chi =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds ht] with w hw
    exact chi_eq_zero hw.le
  rw [hev.deriv_eq, deriv_const]

theorem hasDerivAt_chi_of_two_lt {t : ℝ} (ht : 2 < t) :
    HasDerivAt chi (Real.exp (-t⁻¹) + t * (Real.exp (-t⁻¹) * (t ^ 2)⁻¹)) t := by
  have ht0 : t ≠ 0 := by positivity
  have hinv : HasDerivAt (fun w : ℝ => -w⁻¹) (-(-(t ^ 2)⁻¹)) t := (hasDerivAt_inv ht0).neg
  have hexp : HasDerivAt (fun w : ℝ => Real.exp (-w⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    have := hinv.exp
    simpa using this
  have hmul := (hasDerivAt_id t).mul hexp
  simp only [id, one_mul] at hmul
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with w hw
  exact chi_eq_of_two_le hw.le

theorem norm_deriv_chi_of_two_lt {t : ℝ} (ht : 2 < t) : ‖deriv chi t‖ ≤ 2 := by
  rw [(hasDerivAt_chi_of_two_lt ht).deriv]
  have ht0 : 0 < t := by linarith
  have he : Real.exp (-t⁻¹) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_pos.2 ht0).le)
  have he0 : 0 < Real.exp (-t⁻¹) := Real.exp_pos _
  have hkey : t * (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) = Real.exp (-t⁻¹) * t⁻¹ := by
    field_simp
  rw [hkey]
  have hti : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hti0 : 0 ≤ t⁻¹ := (inv_pos.2 ht0).le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul he hti hti0 zero_le_one]

/-- `χ` is globally Lipschitz. -/
theorem exists_lipschitz_chi : ∃ K : ℝ≥0, LipschitzWith K chi := by
  have hcd : Continuous (deriv chi) := contDiff_chi.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hcd.continuousOn
  refine ⟨Real.toNNReal (max C 2), lipschitzWith_of_nnnorm_deriv_le
    (contDiff_chi.differentiable (by simp)) fun t => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_of_le_right (by norm_num))]
  rcases lt_or_ge t 1 with h1 | h1
  · rw [deriv_chi_of_lt_one h1, norm_zero]
    exact le_max_of_le_right (by norm_num)
  rcases le_or_gt t 3 with h3 | h3
  · exact le_max_of_le_left (hC t ⟨h1, h3⟩)
  · exact le_max_of_le_right (norm_deriv_chi_of_two_lt (by linarith))

/-- C4.5: one Lipschitz constant for every profile `φ_m`, `m > 0`. -/
theorem phi_lipschitz : ∃ K : ℝ≥0, ∀ m : ℝ, 0 < m → LipschitzWith K (phi m) := by
  obtain ⟨K, hK⟩ := exists_lipschitz_chi
  refine ⟨K, fun m hm => LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  rw [phi_eq_chi hm.ne', phi_eq_chi hm.ne', Real.dist_eq, ← sub_div, abs_div, abs_of_pos hm,
    div_le_iff₀ hm]
  have := hK.dist_le_mul (m * u) (m * v)
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hm] at this
  rw [Real.dist_eq]
  linarith [show (K : ℝ) * (m * |u - v|) = K * |u - v| * m by ring]

/-- C4.5: `φ_m(u) → u` as `m → ∞`, for `u ≥ 0`. -/
theorem tendsto_phi {u : ℝ} (hu : 0 ≤ u) : Tendsto (fun m : ℝ => phi m u) atTop (𝓝 u) := by
  rcases hu.eq_or_lt with h0 | hpos
  · subst h0
    simp [phi_zero]
  have hev : (fun m : ℝ => u * Real.exp (-(m * u)⁻¹)) =ᶠ[atTop] fun m => phi m u := by
    filter_upwards [eventually_ge_atTop (2 / u)] with m hm
    have h2 : 2 ≤ m * u := by
      rwa [div_le_iff₀ hpos] at hm
    unfold phi
    rw [bfun_eq_self h2, expNegInvGlue, ite_eq_right (not_le.2 (by linarith))]
  refine Tendsto.congr' hev ?_
  have hlim : Tendsto (fun m : ℝ => -(m * u)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_const hpos)).neg
    simpa using this
  have := (Real.continuous_exp.tendsto 0).comp hlim
  simpa using this.const_mul u

/-- C4.5, sequence form used for the per-`j` choice: `φ_{n+1}(u) → u`. -/
theorem tendsto_phi_nat {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ => phi ((n : ℝ) + 1) u) atTop (𝓝 u) :=
  (tendsto_phi hu).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

end KineticRiesz.Impl.LaneE.C4
