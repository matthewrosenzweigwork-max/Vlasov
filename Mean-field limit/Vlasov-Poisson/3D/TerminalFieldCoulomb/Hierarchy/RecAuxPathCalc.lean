import Mathlib
import TerminalFieldCoulomb.Hierarchy.AuxDynamics
import TerminalFieldCoulomb.Existence.EnergyCalc

/-!
# Calculus and measure helpers for `rec_aux_path` (eq:auxpath, the corresponding source passage)

Deterministic ingredients of the trajectory comparison:

* `le_mul_exp_of_le_add_integral`: integral Grönwall on `[0, T]`;
* `pathwise_le_real`, `pathwise_le_ennreal`: if `u = ∫₀ᵗ d + M` with
  `d ≤ K u + c + h`, then `u(t) ≤ e^{KT}(cT + ∫₀ᵀ h + sup_{[0,T]}|M|)` (the pathwise step behind
  "taking the time supremum, then expectation, and applying Gronwall", the corresponding source passage);
* `lintegral_lintegral_Icc_le` (Tonelli on `[0,T] × Ω`), `lintegral_le_of_lintegral_sq_le`
  (`E X ≤ c` from `E X² ≤ c²`, used after Doob's square inequality, the corresponding source passage);
* the particle quadratic `g_i(y) = |x_i|² + |v_i|²`: smoothness and its first and second
  derivatives; `∑_k |σ_k^{v_i}|² = 6ν` for the noise of `eq:aux` (the Itô correction `6ν`, the corresponding source passage).
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Existence

namespace TerminalFieldCoulomb.Hierarchy

/-- Integral Grönwall on `[0, T]`. -/
theorem le_mul_exp_of_le_add_integral {u : ℝ → ℝ} {T H K : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hu : ContinuousOn u (Icc 0 T)) (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hle : ∀ t ∈ Icc 0 T, u t ≤ H + K * ∫ s in Icc 0 t, u s) :
    ∀ t ∈ Icc 0 T, u t ≤ H * Real.exp (K * T) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  set cl : ℝ → ℝ := fun s => max 0 (min T s) with hcl
  have hclm : ∀ s, cl s ∈ Icc 0 T := fun s => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hcl_of : ∀ s ∈ Icc 0 T, cl s = s := fun s hs => by
    simp only [hcl, min_eq_right hs.2, max_eq_right hs.1]
  set v : ℝ → ℝ := fun s => u (cl s) with hv
  have hvc : Continuous v :=
    hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclm
  set φ : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, v r with hφ
  have hφd : ∀ s, HasDerivAt φ (v s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hvc.intervalIntegrable _ _)
      (hvc.stronglyMeasurableAtFilter _ _) hvc.continuousAt
  have hφeq : ∀ s ∈ Icc 0 T, ∫ r in Icc 0 s, u r = φ s := by
    intro s hs
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs.1] at hr
    simp only [hv, hcl_of r ⟨hr.1, hr.2.trans hs.2⟩]
  have hφ0 : ∀ s ∈ Icc 0 T, 0 ≤ φ s := by
    intro s hs
    exact intervalIntegral.integral_nonneg hs.1 fun r hr => hu0 _ (hclm r)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := φ) (f' := v) (δ := 0) (K := K)
    (ε := H) (a := 0) (b := T) (fun s _ => (hφd s).continuousAt.continuousWithinAt)
    (fun s _ => (hφd s).hasDerivWithinAt) (by simp [hφ])
    (fun s hs => by
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
      rw [Real.norm_of_nonneg (hu0 _ (hclm s)), Real.norm_of_nonneg (hφ0 s hs')]
      have := hle s hs'
      rw [hφeq s hs'] at this
      simp only [hcl_of s hs']
      linarith)
  have h1 := hg t ht
  rw [Real.norm_of_nonneg (hφ0 t ht), sub_zero] at h1
  have hut := hle t ht
  rw [hφeq t ht] at hut
  have hKt : K * t ≤ K * T := mul_le_mul_of_nonneg_left ht.2 hK
  have hexp : Real.exp (K * t) ≤ Real.exp (K * T) := Real.exp_le_exp.2 hKt
  rcases eq_or_lt_of_le hK with h0 | hKp
  · subst h0
    simp only [zero_mul, Real.exp_zero, mul_one] at hut ⊢
    linarith
  · rw [gronwallBound_of_K_ne_0 hKp.ne'] at h1
    simp only [zero_mul, zero_add] at h1
    have : K * φ t ≤ H * (Real.exp (K * t) - 1) := by
      have := mul_le_mul_of_nonneg_left h1 hK
      rwa [← mul_assoc, mul_div_cancel₀ _ hKp.ne'] at this
    nlinarith

/-- Pathwise Itô–Grönwall step (real form). -/
theorem pathwise_le_real {u d h M : ℝ → ℝ} {T K c Mb : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hu : ContinuousOn u (Icc 0 T)) (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hd : IntegrableOn d (Icc 0 T)) (hh : IntegrableOn h (Icc 0 T)) (hh0 : ∀ s, 0 ≤ h s)
    (heq : ∀ t ∈ Icc 0 T, u t = (∫ s in Icc 0 t, d s) + M t)
    (hdle : ∀ s ∈ Icc 0 T, d s ≤ K * u s + c + h s) (hM : ∀ t ∈ Icc 0 T, |M t| ≤ Mb) :
    ∀ t ∈ Icc 0 T, u t ≤ (c * T + (∫ s in Icc 0 T, h s) + Mb) * Real.exp (K * T) := by
  have hT0 : ∀ t ∈ Icc 0 T, 0 ≤ T := fun t ht => ht.1.trans ht.2
  have hMb : ∀ t ∈ Icc 0 T, 0 ≤ Mb := fun t ht => (abs_nonneg _).trans (hM t ht)
  have hH : ∀ t ∈ Icc 0 T, 0 ≤ c * T + (∫ s in Icc 0 T, h s) + Mb := fun t ht => by
    have h1 : 0 ≤ ∫ s in Icc 0 T, h s := setIntegral_nonneg measurableSet_Icc (fun s _ => hh0 s)
    have h2 := mul_nonneg hc (hT0 t ht)
    linarith [hMb t ht]
  intro t ht
  refine le_mul_exp_of_le_add_integral hK (hH t ht) hu hu0 (fun r hr => ?_) t ht
  have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
  have hui : IntegrableOn u (Icc 0 r) := (hu.mono hsub).integrableOn_compact isCompact_Icc
  have h1 : ∫ s in Icc 0 r, d s ≤ ∫ s in Icc 0 r, (K * u s + c + h s) :=
    setIntegral_mono_on (hd.mono_set hsub) (((hui.const_mul K).add
      (integrableOn_const (by simp))).add (hh.mono_set hsub)) measurableSet_Icc
      fun s hs => hdle s (hsub hs)
  have h2 : ∫ s in Icc 0 r, (K * u s + c + h s) =
      K * (∫ s in Icc 0 r, u s) + c * r + ∫ s in Icc 0 r, h s := by
    have e1 := integral_add (μ := volume.restrict (Icc 0 r))
      ((hui.const_mul K).add (integrableOn_const (C := c) (by simp))) (hh.mono_set hsub)
    have e2 := integral_add (μ := volume.restrict (Icc 0 r)) (hui.const_mul K)
      (integrableOn_const (C := c) (by simp))
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2, integral_const_mul, setIntegral_const]
    simp [Real.volume_real_Icc_of_le hr.1, smul_eq_mul, mul_comm]
  have h3 : ∫ s in Icc 0 r, h s ≤ ∫ s in Icc 0 T, h s :=
    setIntegral_mono_set hh (Eventually.of_forall fun s => hh0 s) (Eventually.of_forall hsub)
  have h4 : c * r ≤ c * T := mul_le_mul_of_nonneg_left hr.2 hc
  have h5 := heq r hr
  have h6 : M r ≤ Mb := (le_abs_self _).trans (hM r hr)
  linarith

/-- Pathwise Itô–Grönwall step, `ℝ≥0∞` form. -/
theorem pathwise_le_ennreal {u d h M : ℝ → ℝ} {T K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hu : ContinuousOn u (Icc 0 T)) (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hd : IntegrableOn d (Icc 0 T)) (hhm : Measurable h) (hh0 : ∀ s, 0 ≤ h s)
    (heq : ∀ t ∈ Icc 0 T, u t = (∫ s in Icc 0 t, d s) + M t)
    (hdle : ∀ s ∈ Icc 0 T, d s ≤ K * u s + c + h s) :
    ∀ t ∈ Icc 0 T, ENNReal.ofReal (u t) ≤ ENNReal.ofReal (Real.exp (K * T)) *
      (ENNReal.ofReal (c * T) + (∫⁻ s in Icc 0 T, ENNReal.ofReal (h s)) +
        ⨆ r ∈ Icc 0 T, ‖M r‖ₑ) := by
  intro t ht
  have hE0 : ENNReal.ofReal (Real.exp (K * T)) ≠ 0 := by
    simp [Real.exp_pos]
  by_cases hI : (∫⁻ s in Icc 0 T, ENNReal.ofReal (h s)) = ∞
  · rw [hI]; simp [ENNReal.mul_top hE0]
  by_cases hS : (⨆ r ∈ Icc 0 T, ‖M r‖ₑ) = ∞
  · rw [hS]; simp [ENNReal.mul_top hE0]
  have hhi : IntegrableOn h (Icc 0 T) := by
    refine ⟨hhm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hh0)]
    exact lt_top_iff_ne_top.2 hI
  have hIeq : ∫ s in Icc 0 T, h s = (∫⁻ s in Icc 0 T, ENNReal.ofReal (h s)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh0) hhm.aestronglyMeasurable
  set Mb := (⨆ r ∈ Icc 0 T, ‖M r‖ₑ).toReal with hMb
  have hM : ∀ r ∈ Icc 0 T, |M r| ≤ Mb := by
    intro r hr
    have h1 : ‖M r‖ₑ ≤ ⨆ r ∈ Icc 0 T, ‖M r‖ₑ := le_iSup₂ (f := fun r _ => ‖M r‖ₑ) r hr
    have h2 : (‖M r‖ₑ).toReal ≤ Mb := ENNReal.toReal_mono hS h1
    simpa only [toReal_enorm, Real.norm_eq_abs] using h2
  have hreal := pathwise_le_real hK hc hu hu0 hd hhi hh0 heq hdle hM t ht
  have hI0 : 0 ≤ ∫ s in Icc 0 T, h s := setIntegral_nonneg measurableSet_Icc fun s _ => hh0 s
  have hMb0 : 0 ≤ Mb := ENNReal.toReal_nonneg
  have hcT : 0 ≤ c * T := mul_nonneg hc (ht.1.trans ht.2)
  calc ENNReal.ofReal (u t) ≤ ENNReal.ofReal ((c * T + (∫ s in Icc 0 T, h s) + Mb) *
        Real.exp (K * T)) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add (by positivity)
        hMb0, ENNReal.ofReal_add hcT hI0, hIeq, ENNReal.ofReal_toReal hI, hMb,
        ENNReal.ofReal_toReal hS]

/-- Tonelli bound on `Icc 0 T × Ω`. -/
theorem lintegral_lintegral_Icc_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [SFinite P] {F : ℝ → Ω → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) {T : ℝ} {c : ℝ≥0∞}
    (hc : ∀ s ∈ Icc 0 T, ∫⁻ ω, F s ω ∂P ≤ c) :
    ∫⁻ ω, (∫⁻ s in Icc 0 T, F s ω) ∂P ≤ ENNReal.ofReal T * c := by
  have hm : AEMeasurable (Function.uncurry fun ω s => F s ω) (P.prod (volume.restrict (Icc 0 T))) :=
    (hF.comp measurable_swap).aemeasurable
  rw [lintegral_lintegral_swap hm]
  calc ∫⁻ s in Icc 0 T, ∫⁻ ω, F s ω ∂P ≤ ∫⁻ _ in Icc 0 T, c := setLIntegral_mono measurable_const hc
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]

/-- `E X ≤ c` from `E X² ≤ c²` (AM–GM, no measurability needed). -/
theorem lintegral_le_of_lintegral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ ω, X ω ^ 2 ∂P ≤ ENNReal.ofReal (c ^ 2)) : ∫⁻ ω, X ω ∂P ≤ ENNReal.ofReal c := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set e : ℝ := c + ε with he
  have he0 : 0 < e := by have : (0 : ℝ) < ε := hε; linarith
  have hpt : ∀ x : ℝ≥0∞, ENNReal.ofReal (2 * e) * x ≤ x ^ 2 + ENNReal.ofReal (e ^ 2) := by
    intro x
    rcases eq_or_ne x ∞ with rfl | hx
    · simp
    · rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x.toReal - e)])
  have h1 : ENNReal.ofReal (2 * e) * ∫⁻ ω, X ω ∂P ≤ ENNReal.ofReal (2 * e) * ENNReal.ofReal e := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ ω, ENNReal.ofReal (2 * e) * X ω ∂P ≤ ∫⁻ ω, (X ω ^ 2 + ENNReal.ofReal (e ^ 2)) ∂P :=
          lintegral_mono fun ω => hpt (X ω)
      _ = (∫⁻ ω, X ω ^ 2 ∂P) + ENNReal.ofReal (e ^ 2) := by
          rw [lintegral_add_right _ measurable_const]; simp
      _ ≤ ENNReal.ofReal (e ^ 2) + ENNReal.ofReal (e ^ 2) := by
          gcongr
          exact h.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc (by linarith) 2))
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul
            (by positivity)]
          congr 1; ring
  have h2 := (ENNReal.mul_le_mul_iff_right (by simp; positivity) ENNReal.ofReal_ne_top).1 h1
  refine h2.trans (le_of_eq ?_)
  rw [he, ENNReal.ofReal_add hc (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

variable {N : ℕ}

theorem hasDerivAt_partSq_line (i : Fin N) (y d : PS N) :
    HasDerivAt (fun r : ℝ => ‖(y + r • d).1 i‖ ^ 2 + ‖(y + r • d).2 i‖ ^ 2)
      (2 * ⟪y.1 i, d.1 i⟫ + 2 * ⟪y.2 i, d.2 i⟫) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => y.1 i + r • d.1 i) (d.1 i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (d.1 i)).const_add (y.1 i)
  have h2 : HasDerivAt (fun r : ℝ => y.2 i + r • d.2 i) (d.2 i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (d.2 i)).const_add (y.2 i)
  have := (h1.norm_sq).add (h2.norm_sq)
  simp only [zero_smul, add_zero] at this
  convert this using 1

theorem contDiff_partSq (i : Fin N) :
    ContDiff ℝ 2 (fun y : PS N => ‖y.1 i‖ ^ 2 + ‖y.2 i‖ ^ 2) := by
  have h1 : ContDiff ℝ 2 (fun y : PS N => y.1 i) := by fun_prop
  have h2 : ContDiff ℝ 2 (fun y : PS N => y.2 i) := by fun_prop
  exact (h1.norm_sq ℝ).add (h2.norm_sq ℝ)

theorem fderiv_partSq_apply (i : Fin N) (y d : PS N) :
    fderiv ℝ (fun y : PS N => ‖y.1 i‖ ^ 2 + ‖y.2 i‖ ^ 2) y d =
      2 * ⟪y.1 i, d.1 i⟫ + 2 * ⟪y.2 i, d.2 i⟫ :=
  Existence.fderiv_apply_of_line ((contDiff_partSq i).differentiable (by norm_num) y)
    (hasDerivAt_partSq_line i y d)

theorem fderiv_fderiv_partSq_apply (i : Fin N) (y d : PS N) :
    fderiv ℝ (fderiv ℝ (fun y : PS N => ‖y.1 i‖ ^ 2 + ‖y.2 i‖ ^ 2)) y d d =
      2 * ‖d.1 i‖ ^ 2 + 2 * ‖d.2 i‖ ^ 2 := by
  set g := fun y : PS N => ‖y.1 i‖ ^ 2 + ‖y.2 i‖ ^ 2 with hg
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) y :=
    ((contDiff_partSq i).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
  have hD : HasFDerivAt (fun y' => fderiv ℝ g y' d)
      ((fderiv ℝ g y).comp (0 : PS N →L[ℝ] PS N) + (fderiv ℝ (fderiv ℝ g) y).flip d) y :=
    hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const d y)
  have hline : HasDerivAt (fun r : ℝ => fderiv ℝ g (y + r • d) d)
      (2 * ‖d.1 i‖ ^ 2 + 2 * ‖d.2 i‖ ^ 2) 0 := by
    have e : (fun r : ℝ => fderiv ℝ g (y + r • d) d) = fun r =>
        (2 * ⟪y.1 i, d.1 i⟫ + 2 * ⟪y.2 i, d.2 i⟫) + r * (2 * ‖d.1 i‖ ^ 2 + 2 * ‖d.2 i‖ ^ 2) := by
      funext r
      rw [hg, fderiv_partSq_apply]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
        RCLike.conj_to_real]
      ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * ‖d.1 i‖ ^ 2 + 2 * ‖d.2 i‖ ^ 2)).const_add
      (2 * ⟪y.1 i, d.1 i⟫ + 2 * ⟪y.2 i, d.2 i⟫)
  have := Existence.fderiv_apply_of_line hD.differentiableAt hline
  rw [hD.fderiv] at this
  simpa using this

theorem sum_norm_sq_noiseVec_at {ν : ℝ} (hν : 0 ≤ ν) (i : Fin N) :
    ∑ k, ‖(noiseVec N ν k).2 i‖ ^ 2 = 6 * ν := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [noiseVec, Pi.single_eq_same, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by linarith)]
    simp; ring
  · intro j _ hj
    simp [noiseVec, hj.symm]
  · simp

end TerminalFieldCoulomb.Hierarchy
