import Mathlib
import TerminalFieldCoulomb.Potential.PresKernelIntegrals
import TerminalFieldCoulomb.Cube.MinkowskiIntegral

/-!
# `L^p` bounds for `K∗φ_a` and its gradient, and `L^p` translations (for the corresponding source passage)

Source (the corresponding source passage): "`‖∇(K∗φ_a)‖_p ≤ C a^{-3+3/p} ≤ C a^{-3}` for `p ≥ 2`, by radial integration …
Translations in `L^p` along the particle paths give Lipschitz constant …".

* `eLpNorm_le_of_norm_le_maxInvPow`: a function with `‖g z‖ ≤ C max(‖z‖, a)^{-k}`, `k ≥ 2`,
  `0 < a ≤ 1`, has `‖g‖_p ≤ C c_k a^{-k}` for every `p ≥ 2`, with `c_k` depending only on `k`
  (scaling `z = a w` and `∫ max(‖w‖, 1)^{-2k} < ∞`);
* `eLpNorm_fderiv_kernelSmooth_le` (`k = 3`) and `eLpNorm_kernelSmooth_le` (`k = 2`): the
  constants depend only on the mollifier;
* `eLpNorm_translate_sub_le`: `‖g(· - y) - g(· - y')‖_p ≤ |y - y'| ‖Dg‖_p` for `C¹` `g`
  (fundamental theorem of calculus along the segment, the Minkowski integral inequality and
  translation invariance).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Function Metric
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

/-- `∫ max(‖w‖, 1)^{-2k}` over `ℝ³` is finite for `k ≥ 2`. -/
theorem integrable_maxInvPow_one {k : ℕ} (hk : 2 ≤ k) :
    Integrable fun w : Space => ((max ‖w‖ 1) ^ (2 * k))⁻¹ := by
  have h3 : ((Module.finrank ℝ Space : ℕ) : ℝ) < (2 * k : ℕ) := by
    have : Module.finrank ℝ Space = 3 := by simp [Space]
    rw [this]; exact_mod_cast (by omega : 3 < 2 * k)
  refine ((integrable_one_add_norm (μ := (volume : Measure Space)) h3).const_mul
    ((2 : ℝ) ^ (2 * k))).mono' (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
  have hm : 0 < max ‖w‖ 1 := lt_max_of_lt_right one_pos
  have h1 : (1 + ‖w‖) / 2 ≤ max ‖w‖ 1 := by
    rcases le_total ‖w‖ 1 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [show (2 : ℝ) ^ (2 * k) * ((1 + ‖w‖) ^ (2 * k))⁻¹ = (((1 + ‖w‖) / 2) ^ (2 * k))⁻¹ by
    rw [div_pow, inv_div, div_eq_mul_inv]]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 _)

/-- **Decay to `L^p`**: if `‖g z‖ ≤ C max(‖z‖, a)^{-k}` with `k ≥ 2`, `0 < a ≤ 1`, then for every
`p ≥ 2`, `‖g‖_p ≤ C c_k a^{-k}`, `c_k = max 1 (∫ max(‖w‖,1)^{-2k})` (independent of `a`, `p`). -/
theorem eLpNorm_le_of_norm_le_maxInvPow {E : Type*} [NormedAddCommGroup E] {g : Space → E}
    (hg : AEStronglyMeasurable g volume) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (ha1 : a ≤ 1)
    {k : ℕ} (hk : 2 ≤ k) (hgb : ∀ z, ‖g z‖ ≤ C * ((max ‖z‖ a) ^ k)⁻¹) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm g (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * max 1 (∫ w : Space, ((max ‖w‖ 1) ^ (2 * k))⁻¹) * (a ^ k)⁻¹) := by
  set I : ℝ := ∫ w : Space, ((max ‖w‖ 1) ^ (2 * k))⁻¹ with hI
  set m : Space → ℝ := fun z : Space => ((max ‖z‖ a) ^ k)⁻¹ with hm
  set A : ℝ := (a ^ k)⁻¹ with hA
  have hp0 : 0 < p := by linarith
  have hmax : ∀ z : Space, 0 < max ‖z‖ a := fun z => lt_max_of_lt_right ha
  have hm0 : ∀ z, 0 ≤ m z := fun z => by have := hmax z; positivity
  have hmA : ∀ z, m z ≤ A := fun z =>
    inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le (le_max_right _ _) _)
  have hA1 : 1 ≤ A := one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ ha.le ha1)
  -- `∫ m² = a^{3 - 2k} I` by scaling
  have hscale : ∀ z : Space, m z ^ 2 = (a ^ (2 * k))⁻¹ * ((max ‖a⁻¹ • z‖ 1) ^ (2 * k))⁻¹ :=
    fun z => by
      have e : max ‖a⁻¹ • z‖ 1 = max ‖z‖ a / a := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le), ← max_div_div_right ha.le,
          div_self ha.ne', div_eq_inv_mul]
      have hz := (hmax z).ne'
      rw [e, div_pow, hm]
      simp only
      field_simp
      ring
  have hint : Integrable fun z : Space => m z ^ 2 := by
    have := ((integrable_maxInvPow_one hk).comp_smul (inv_ne_zero ha.ne')).const_mul
      ((a ^ (2 * k))⁻¹)
    exact this.congr (Filter.Eventually.of_forall fun z => (hscale z).symm)
  have hintm : ∫ z : Space, m z ^ 2 = a ^ 3 * (a ^ (2 * k))⁻¹ * I := by
    simp_rw [hscale]
    rw [integral_const_mul,
      Measure.integral_comp_smul volume (fun w : Space => ((max ‖w‖ 1) ^ (2 * k))⁻¹) a⁻¹]
    have : Module.finrank ℝ Space = 3 := by simp [Space]
    rw [this, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul]
    ring
  have hI0 : 0 ≤ I := integral_nonneg fun w => by
    have : 0 < max ‖w‖ 1 := lt_max_of_lt_right one_pos
    positivity
  -- the `L^p` norm of `m`
  have hmp : eLpNorm m (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (max 1 I * A) := by
    have hp0' : ENNReal.ofReal p ≠ 0 := by simp [hp0]
    have hmc : Continuous m :=
      Continuous.inv₀ (by fun_prop) (fun z => (pow_pos (hmax z) k).ne')
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' ENNReal.ofReal_ne_top hmc.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    have hpt : ∀ z, ‖m z‖ₑ ^ p ≤ ENNReal.ofReal (A ^ (p - 2)) * ENNReal.ofReal (m z ^ 2) := by
      intro z
      rw [Real.enorm_eq_ofReal (hm0 z), ENNReal.ofReal_rpow_of_nonneg (hm0 z) hp0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc m z ^ p = m z ^ (p - 2) * m z ^ (2 : ℝ) := by
            rw [← Real.rpow_add_of_nonneg (hm0 z) (by linarith) (by norm_num)]; ring_nf
        _ ≤ A ^ (p - 2) * m z ^ 2 := by
            rw [Real.rpow_two]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hm0 z) (hmA z) (by linarith)) (by positivity)
    have hlint : ∫⁻ z, ‖m z‖ₑ ^ p ≤ ENNReal.ofReal (A ^ p * I) := by
      calc ∫⁻ z, ‖m z‖ₑ ^ p ≤ ∫⁻ z, ENNReal.ofReal (A ^ (p - 2)) * ENNReal.ofReal (m z ^ 2) :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (A ^ (p - 2)) * ENNReal.ofReal (∫ z, m z ^ 2) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ofReal_integral_eq_lintegral_ofReal hint
                (Filter.Eventually.of_forall fun z => by positivity)]
        _ ≤ ENNReal.ofReal (A ^ p * I) := by
            rw [← ENNReal.ofReal_mul (by positivity), hintm]
            refine ENNReal.ofReal_le_ofReal ?_
            have hA2 : A ^ (p - 2) * (a ^ (2 * k))⁻¹ = A ^ p := by
              rw [Real.rpow_sub (by positivity), Real.rpow_two, hA, pow_mul, inv_pow]
              field_simp
              ring
            have ha3 : a ^ 3 ≤ 1 := pow_le_one₀ ha.le ha1
            calc A ^ (p - 2) * (a ^ 3 * (a ^ (2 * k))⁻¹ * I)
                = a ^ 3 * (A ^ (p - 2) * (a ^ (2 * k))⁻¹) * I := by ring
              _ = a ^ 3 * (A ^ p * I) := by rw [hA2]; ring
              _ ≤ 1 * (A ^ p * I) :=
                  mul_le_mul_of_nonneg_right ha3 (by positivity)
              _ = A ^ p * I := one_mul _
    calc (∫⁻ z, ‖m z‖ₑ ^ p) ^ (1 / p) ≤ ENNReal.ofReal (A ^ p * I) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = ENNReal.ofReal (A * I ^ (1 / p)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hI0, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ ENNReal.ofReal (max 1 I * A) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rcases le_total I 1 with h | h
          · exact (Real.rpow_le_one hI0 h (by positivity)).trans (le_max_left _ _)
          · exact (Real.rpow_le_self_of_one_le h (by
              rw [div_le_one hp0]; linarith)).trans (le_max_right _ _)
  calc eLpNorm g (ENNReal.ofReal p) volume ≤ eLpNorm (fun z => C * m z) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_real hg hgb
    _ = ENNReal.ofReal C * eLpNorm m (ENNReal.ofReal p) volume := by
        rw [show (fun z => C * m z) = C • m from rfl, eLpNorm_const_smul,
          Real.enorm_eq_ofReal hC]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (max 1 I * A) := by gcongr
    _ = ENNReal.ofReal (C * max 1 I * A) := by
        rw [← ENNReal.ofReal_mul hC]; ring_nf

/-- **`‖∇(K∗φ_a)‖_p ≤ C a^{-3}`** for `p ≥ 2`, `0 < a ≤ 1`; `C` depends only on `φ`. -/
theorem eLpNorm_fderiv_kernelSmooth_le {φ : Space → ℝ} (hφ : IsRadialMollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ p : ℝ, 2 ≤ p →
      eLpNorm (fderiv ℝ (kernelSmooth φ a)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * (a ^ 3)⁻¹) := by
  obtain ⟨C₀, hC₀, hC⟩ := hφ.exists_bound_fderiv_kernelSmooth
  refine ⟨C₀ * max 1 (∫ w : Space, ((max ‖w‖ 1) ^ (2 * 3))⁻¹),
    mul_nonneg hC₀ (le_max_of_le_left zero_le_one), fun a ha ha1 p hp => ?_⟩
  exact eLpNorm_le_of_norm_le_maxInvPow
    ((hφ.contDiff_kernelSmooth ha).continuous_fderiv (by simp)).aestronglyMeasurable hC₀ ha ha1
    (k := 3) (by norm_num) (fun z => by simpa using hC a ha z) hp

/-- **`‖K∗φ_a‖_p ≤ C a^{-2}`** for `p ≥ 2`, `0 < a ≤ 1`; `C` depends only on `φ`. -/
theorem eLpNorm_kernelSmooth_le {φ : Space → ℝ} (hφ : IsRadialMollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ p : ℝ, 2 ≤ p →
      eLpNorm (kernelSmooth φ a) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * (a ^ 2)⁻¹) := by
  obtain ⟨C₀, hC₀, hC⟩ := hφ.exists_bound_kernelSmooth_zero
  refine ⟨C₀ * max 1 (∫ w : Space, ((max ‖w‖ 1) ^ (2 * 2))⁻¹),
    mul_nonneg hC₀ (le_max_of_le_left zero_le_one), fun a ha ha1 p hp => ?_⟩
  exact eLpNorm_le_of_norm_le_maxInvPow
    (hφ.contDiff_kernelSmooth ha).continuous.aestronglyMeasurable hC₀ ha ha1
    (k := 2) le_rfl (fun z => hC a ha z) hp

/-- **Translations in `L^p`**: for `C¹` `g`, `‖g(· - y) - g(· - y')‖_p ≤ |y - y'| ‖Dg‖_p`. -/
theorem eLpNorm_translate_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {g : Space → E} (hg : ContDiff ℝ 1 g) (y y' : Space) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x => g (x - y) - g (x - y')) (ENNReal.ofReal p) volume ≤
      ‖y - y'‖ₑ * eLpNorm (fun z => ‖fderiv ℝ g z‖) (ENNReal.ofReal p) volume := by
  set h : Space := y' - y with hh
  have hDc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  set G : ℝ → Space → ℝ := fun θ x => ‖fderiv ℝ g (x - y' + θ • h)‖ with hG
  have hGc : Continuous (uncurry G) := by
    simp only [hG]; fun_prop
  have hpt : ∀ x, ‖g (x - y) - g (x - y')‖ ≤ ‖h‖ * ∫ θ in (0 : ℝ)..1, G θ x := by
    intro x
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ : ℝ => g (x - y' + θ • h))
        (fderiv ℝ g (x - y' + θ • h) h) θ := fun θ _ => by
      have h1 : HasDerivAt (fun θ : ℝ => x - y' + θ • h) h θ := by
        simpa using ((hasDerivAt_id θ).smul_const h).const_add (x - y')
      exact ((hg.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt θ h1
    have hcont : Continuous fun θ : ℝ => fderiv ℝ g (x - y' + θ • h) h := by fun_prop
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 1)
    have e1 : x - y' + (1 : ℝ) • h = x - y := by simp [hh]
    have e0 : x - y' + (0 : ℝ) • h = x - y' := by simp
    simp only [e1, e0] at e
    rw [← e]
    calc ‖∫ θ in (0 : ℝ)..1, fderiv ℝ g (x - y' + θ • h) h‖
        ≤ ∫ θ in (0 : ℝ)..1, ‖fderiv ℝ g (x - y' + θ • h) h‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ θ in (0 : ℝ)..1, ‖h‖ * G θ x := by
          have hGx : Continuous fun θ : ℝ => ‖h‖ * G θ x :=
            by simp only [hG]; fun_prop
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont.norm.intervalIntegrable 0 1) (hGx.intervalIntegrable 0 1) fun θ _ => ?_
          calc ‖fderiv ℝ g (x - y' + θ • h) h‖ ≤ ‖fderiv ℝ g (x - y' + θ • h)‖ * ‖h‖ :=
                (fderiv ℝ g _).le_opNorm h
            _ = ‖h‖ * G θ x := mul_comm _ _
      _ = ‖h‖ * ∫ θ in (0 : ℝ)..1, G θ x := intervalIntegral.integral_const_mul _ _
  have hmeas : AEStronglyMeasurable (fun x => g (x - y) - g (x - y')) volume :=
    ((hg.continuous.comp (continuous_id.sub continuous_const)).sub
      (hg.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  have hM := eLpNorm_intervalIntegral_le (ν := (volume : Measure Space)) zero_le_one
    (g := G) hGc.aestronglyMeasurable hp
  have htr : ∀ θ, eLpNorm (G θ) (ENNReal.ofReal p) volume =
      eLpNorm (fun z => ‖fderiv ℝ g z‖) (ENNReal.ofReal p) volume := fun θ => by
    have := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
      (hDc.norm.aestronglyMeasurable (μ := volume))
      (measurePreserving_add_right (volume : Measure Space) (θ • h - y'))
    rw [← this]
    congr 1
    funext x
    simp only [hG, comp_apply]
    congr 2
    abel
  calc eLpNorm (fun x => g (x - y) - g (x - y')) (ENNReal.ofReal p) volume
      ≤ eLpNorm (fun x => ‖h‖ * ∫ θ in (0 : ℝ)..1, G θ x) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_real hmeas hpt
    _ = ‖h‖ₑ * eLpNorm (fun x => ∫ θ in (0 : ℝ)..1, G θ x) (ENNReal.ofReal p) volume := by
        rw [show (fun x => ‖h‖ * ∫ θ in (0 : ℝ)..1, G θ x) =
          ‖h‖ • (fun x => ∫ θ in (0 : ℝ)..1, G θ x) from rfl, eLpNorm_const_smul, enorm_norm]
    _ ≤ ‖h‖ₑ * ∫⁻ θ in Ioc (0 : ℝ) 1, eLpNorm (G θ) (ENNReal.ofReal p) volume := by gcongr
    _ = ‖y - y'‖ₑ * eLpNorm (fun z => ‖fderiv ℝ g z‖) (ENNReal.ofReal p) volume := by
        simp_rw [htr]
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one, hh,
          ← enorm_neg, neg_sub]

end TerminalFieldCoulomb.Cube
