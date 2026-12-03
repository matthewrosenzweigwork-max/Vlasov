import Mathlib
import TerminalFieldCoulomb.Cube.KernelLpScale
import TerminalFieldCoulomb.Cube.SignedEstimate
import TerminalFieldCoulomb.Glassey.Analytic.EnergyConservation
import TerminalFieldCoulomb.Prescribed.FieldRegularity

/-!
# Time regularity of `‖D_t‖_p` (for the mesh-to-all-`t` step, the corresponding source passage)

`D = (K∗φ_a) ∗ (μ^x - ρ)` (`cubeSignedD`).  For `0 < a ≤ 1` and `p ≥ 2`:

* `eLpNorm_empSmoothField_sub_le` (empirical term, "translations in `L^p` along the particle
  paths"): if every particle moved by at most `δ`, the empirical field moved by at most
  `C a^{-3} δ` in `L^p`;
* `eLpNorm_mollRho_sub_le` (deterministic term): `‖K_a ∗ ρ - K_a ∗ ρ'‖_p ≤ ‖ρ - ρ'‖_1 ‖K_a‖_p`
  (Minkowski); with `lintegral_rho_sub_le`, `‖ρ_t - ρ_u‖_1 ≤ L |t - u|` on `[0, T]` (the bounded
  `∂_t f` on the bounded support).  This replaces the source's coupling of `f⁰` along its
  characteristics; the resulting bound is of the same form (`C_T a^{-2} |t - u| ≤ C_T a^{-3}|t-u|`);
* `eLpNorm_cubeSignedD_sub_le`: `‖D_t - D_u‖_p ≤ C a^{-3} (δ + |t - u|)` with `C` depending only on
  `(f, φ, T)`;
* `intervalIntegral_mul_sub_le_of_le`: the increase of `t ↦ ∫₀ᵗ (t - s) g(s) ds` for `g ≥ 0`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Function Metric
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Hierarchy

/-- **Empirical term**: `‖N⁻¹∑ⱼ K_a(· - Xⱼ) - N⁻¹∑ⱼ K_a(· - X'ⱼ)‖_p ≤ C a^{-3} δ` when every
`‖Xⱼ - X'ⱼ‖ ≤ δ`; `C` depends only on `φ`. -/
theorem eLpNorm_empSmoothField_sub_le {φ : Space → ℝ} (hφ : IsRadialMollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ p : ℝ, 2 ≤ p → ∀ (N : ℕ)
      (X X' : Existence.Cfg N) (δ : ℝ), (∀ j, ‖X j - X' j‖ ≤ δ) →
      eLpNorm (empSmoothField φ a N X - empSmoothField φ a N X') (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * (a ^ 3)⁻¹ * δ) := by
  obtain ⟨C, hC0, hC⟩ := eLpNorm_fderiv_kernelSmooth_le hφ
  refine ⟨C, hC0, fun a ha ha1 p hp N X X' δ hδ => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hK : ContDiff ℝ 1 (kernelSmooth φ a) := (hφ.contDiff_kernelSmooth ha).of_le (by simp)
  have e : empSmoothField φ a N X - empSmoothField φ a N X' =
      (N : ℝ)⁻¹ • ∑ j, fun y => kernelSmooth φ a (y - X j) - kernelSmooth φ a (y - X' j) := by
    funext y
    simp [empSmoothField, smul_sub, Finset.sum_sub_distrib]
  have hj : ∀ j, eLpNorm (fun y => kernelSmooth φ a (y - X j) - kernelSmooth φ a (y - X' j))
      (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C * (a ^ 3)⁻¹ * δ) := fun j => by
    refine (eLpNorm_translate_sub_le hK (X j) (X' j) hp1).trans ?_
    rw [eLpNorm_norm _ ((hφ.contDiff_kernelSmooth ha).continuous_fderiv
      (by simp)).aestronglyMeasurable]
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ j)
    calc ‖X j - X' j‖ₑ * eLpNorm (fderiv ℝ (kernelSmooth φ a)) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal δ * ENNReal.ofReal (C * (a ^ 3)⁻¹) := by
          gcongr
          · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hδ j)
          · exact hC a ha ha1 p hp
      _ = ENNReal.ofReal (C * (a ^ 3)⁻¹ * δ) := by
          rw [← ENNReal.ofReal_mul hδ0]; ring_nf
  rw [e, eLpNorm_const_smul]
  calc ‖(N : ℝ)⁻¹‖ₑ * eLpNorm (∑ j, fun y => kernelSmooth φ a (y - X j) -
        kernelSmooth φ a (y - X' j)) (ENNReal.ofReal p) volume
      ≤ ‖(N : ℝ)⁻¹‖ₑ * ∑ j, eLpNorm (fun y => kernelSmooth φ a (y - X j) -
        kernelSmooth φ a (y - X' j)) (ENNReal.ofReal p) volume := by
        gcongr
        exact eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hp1)
    _ ≤ ‖(N : ℝ)⁻¹‖ₑ * ∑ _j : Fin N, ENNReal.ofReal (C * (a ^ 3)⁻¹ * δ) := by
        gcongr with j; exact hj j
    _ ≤ ENNReal.ofReal (C * (a ^ 3)⁻¹ * δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h; simp
        · have : ‖(N : ℝ)⁻¹‖ₑ * (N : ℝ≥0∞) = 1 := by
            rw [← ofReal_norm, Real.norm_of_nonneg (by positivity),
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
              inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
          rw [this, one_mul]

/-- **Deterministic term** (Minkowski): `‖K_a ∗ ρ - K_a ∗ ρ'‖_p ≤ ‖ρ - ρ'‖_1 ‖K_a‖_p`. -/
theorem eLpNorm_mollRho_sub_le {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a)
    {ρ ρ' : Space → ℝ} (hρ : Integrable ρ) (hρ' : Integrable ρ') {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun y => (∫ w, ρ w • kernelSmooth φ a (y - w)) -
        ∫ w, ρ' w • kernelSmooth φ a (y - w)) (ENNReal.ofReal p) volume ≤
      (∫⁻ w, ‖ρ w - ρ' w‖ₑ) * eLpNorm (kernelSmooth φ a) (ENNReal.ofReal p) volume := by
  obtain ⟨Cb, -, hCb⟩ := norm_kernelSmooth_le hφ ha
  have hKc : Continuous (kernelSmooth φ a) := (hφ.contDiff_kernelSmooth ha).continuous
  have hint : ∀ {r : Space → ℝ}, Integrable r → ∀ y,
      Integrable fun w => r w • kernelSmooth φ a (y - w) := fun {r} hr y =>
    Integrable.mono' (hr.norm.mul_const Cb)
      (hr.aestronglyMeasurable.smul
        (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hCb _) (norm_nonneg _))
  have e : (fun y => (∫ w, ρ w • kernelSmooth φ a (y - w)) -
      ∫ w, ρ' w • kernelSmooth φ a (y - w)) =
      fun y => ∫ w, (ρ w - ρ' w) • kernelSmooth φ a (y - w) := by
    funext y
    rw [← integral_sub (hint hρ y) (hint hρ' y)]
    simp only [sub_smul]
  rw [e]
  have hg : AEStronglyMeasurable
      (uncurry fun (w y : Space) => (ρ w - ρ' w) • kernelSmooth φ a (y - w))
      ((volume : Measure Space).prod volume) :=
    ((hρ.sub hρ').aestronglyMeasurable.comp_fst).smul
      (hKc.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
  refine (eLpNorm_integral_le_lintegral_eLpNorm hg hp).trans (le_of_eq ?_)
  have htr : ∀ w, eLpNorm (fun y => (ρ w - ρ' w) • kernelSmooth φ a (y - w))
      (ENNReal.ofReal p) volume =
      ‖ρ w - ρ' w‖ₑ * eLpNorm (kernelSmooth φ a) (ENNReal.ofReal p) volume := fun w => by
    rw [show (fun y => (ρ w - ρ' w) • kernelSmooth φ a (y - w)) =
      (ρ w - ρ' w) • (kernelSmooth φ a ∘ fun y => y + (-w)) by
        funext y; simp [sub_eq_add_neg], eLpNorm_const_smul,
      eLpNorm_comp_measurePreserving hKc.aestronglyMeasurable
        (measurePreserving_add_right volume (-w))]
  simp_rw [htr]
  exact lintegral_mul_const'' _ (hρ.sub hρ').aestronglyMeasurable.enorm

/-- **`‖ρ_t - ρ_u‖_1 ≤ L |t - u|`** on `[0, T]` (bounded `∂_t f` on the bounded support). -/
theorem lintegral_rho_sub_le {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) (T : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
      ∫⁻ w, ‖spatialDensity f t w - spatialDensity f u w‖ₑ ≤ ENNReal.ofReal (L * |t - u|) := by
  obtain ⟨R, -, hB⟩ := Prescribed.exists_isC1Bounded hf hfs T
  have hA := hB.toAnalytic
  obtain ⟨C, hC⟩ := Analytic.exists_tderiv_bound hA (Prescribed.vlasovEqOn hf T)
  set c : ℝ := max C 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcb : ∀ t ∈ Icc 0 T, ∀ z, |Analytic.tderiv f t z| ≤ c := fun t ht z =>
    (hC t ht z).trans (le_max_left _ _)
  set S : Set Space := closedBall (0 : Space) R with hS
  have hSm : MeasurableSet S := measurableSet_closedBall
  have hSf : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  set V : ℝ := volume.real S with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨c * V * V, by positivity, fun t ht u hu => ?_⟩
  have hzero : ∀ s ∈ Icc 0 T, ∀ w v, (w ∉ S ∨ v ∉ S) → f s (phase w v) = 0 := by
    intro s hs w v hwv
    by_contra hne
    obtain ⟨h1, h2⟩ := hB.support s hs w v hne
    rcases hwv with h | h
    · exact h (mem_closedBall_zero_iff.2 h1)
    · exact h (mem_closedBall_zero_iff.2 h2)
  have hpt : ∀ w, ‖spatialDensity f t w - spatialDensity f u w‖ ≤
      S.indicator (fun _ => c * |t - u| * V) w := by
    intro w
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      have e : spatialDensity f t w - spatialDensity f u w =
          ∫ v, (f t (phase w v) - f u (phase w v)) :=
        (integral_sub (hf.2.2.1 t ht.1 w) (hf.2.2.1 u hu.1 w)).symm
      rw [e]
      have hg : Integrable (S.indicator fun _ : Space => c * |t - u|) :=
        (integrableOn_const hSf).integrable_indicator hSm
      refine (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun v => ?_)).trans
        (le_of_eq ?_)
      · by_cases hv : v ∈ S
        · rw [indicator_of_mem hv, Real.norm_eq_abs]
          exact Analytic.abs_sub_le_time hA hcb ht hu _
        · rw [indicator_of_notMem hv, hzero t ht w v (Or.inr hv), hzero u hu w v (Or.inr hv),
            sub_zero, norm_zero]
      · rw [integral_indicator_const _ hSm, smul_eq_mul]; ring
    · rw [indicator_of_notMem hw]
      have h0 : ∀ s ∈ Icc 0 T, spatialDensity f s w = 0 := fun s hs => by
        unfold spatialDensity
        rw [integral_congr_ae (g := fun _ => (0 : ℝ))
          (Filter.Eventually.of_forall fun v => hzero s hs w v (Or.inl hw))]
        simp
      rw [h0 t ht, h0 u hu, sub_zero, norm_zero]
  calc ∫⁻ w, ‖spatialDensity f t w - spatialDensity f u w‖ₑ
      ≤ ∫⁻ w, S.indicator (fun _ => ENNReal.ofReal (c * |t - u| * V)) w := by
        refine lintegral_mono fun w => ?_
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (hpt w)).trans (le_of_eq ?_)
        by_cases hw : w ∈ S
        · simp [indicator_of_mem hw]
        · simp [indicator_of_notMem hw]
    _ = ENNReal.ofReal (c * V * V * |t - u|) := by
        rw [lintegral_indicator_const hSm, ← ENNReal.ofReal_toReal hSf,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← measureReal_def, ← hV]; ring

/-- **Time regularity of `D`**: with `C` depending only on `(f, φ, T)`, for `0 < a ≤ 1`, `p ≥ 2`,
configurations with `‖Xⱼ - X'ⱼ‖ ≤ δ` and `t, u ∈ [0, T]`,
`‖D(X, ρ_t) - D(X', ρ_u)‖_p ≤ C a^{-3} (δ + |t - u|)`. -/
theorem eLpNorm_cubeSignedD_sub_le {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ p : ℝ, 2 ≤ p → ∀ (N : ℕ)
      (X X' : Existence.Cfg N) (δ : ℝ), 0 ≤ δ → (∀ j, ‖X j - X' j‖ ≤ δ) →
      ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
      eLpNorm (cubeSignedD φ a N X (spatialDensity f t) -
          cubeSignedD φ a N X' (spatialDensity f u)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * (a ^ 3)⁻¹ * (δ + |t - u|)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := eLpNorm_empSmoothField_sub_le hφ
  obtain ⟨C₂, hC₂, h₂⟩ := eLpNorm_kernelSmooth_le hφ
  obtain ⟨L, hL, hρ⟩ := lintegral_rho_sub_le hf hfs T
  refine ⟨C₁ + C₂ * L, by positivity, fun a ha ha1 p hp N X X' δ hδ0 hδ t ht u hu => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hit := integrable_spatialDensity_of_vp hf hfs ht
  have hiu := integrable_spatialDensity_of_vp hf hfs hu
  have e : cubeSignedD φ a N X (spatialDensity f t) - cubeSignedD φ a N X' (spatialDensity f u) =
      (empSmoothField φ a N X - empSmoothField φ a N X') -
        fun y => (∫ w, spatialDensity f t w • kernelSmooth φ a (y - w)) -
          ∫ w, spatialDensity f u w • kernelSmooth φ a (y - w) := by
    funext y; simp [cubeSignedD]; abel
  rw [e]
  have hKa : (a ^ 2)⁻¹ ≤ (a ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one ha.le ha1 (by norm_num))
  have htu : 0 ≤ |t - u| := abs_nonneg _
  refine (eLpNorm_sub_le (ENNReal.one_le_ofReal.2 hp1)).trans ?_
  calc eLpNorm (empSmoothField φ a N X - empSmoothField φ a N X') (ENNReal.ofReal p) volume +
        eLpNorm (fun y => (∫ w, spatialDensity f t w • kernelSmooth φ a (y - w)) -
          ∫ w, spatialDensity f u w • kernelSmooth φ a (y - w)) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal (C₁ * (a ^ 3)⁻¹ * δ) +
          ENNReal.ofReal (L * |t - u|) * ENNReal.ofReal (C₂ * (a ^ 2)⁻¹) := by
        gcongr
        · exact h₁ a ha ha1 p hp N X X' δ hδ
        · exact (eLpNorm_mollRho_sub_le hφ ha hit hiu hp1).trans
            (mul_le_mul' (hρ t ht u hu) (h₂ a ha ha1 p hp))
    _ = ENNReal.ofReal (C₁ * (a ^ 3)⁻¹ * δ + C₂ * L * (a ^ 2)⁻¹ * |t - u|) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        ring_nf
    _ ≤ ENNReal.ofReal ((C₁ + C₂ * L) * (a ^ 3)⁻¹ * (δ + |t - u|)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : 0 ≤ (a ^ 3)⁻¹ := by positivity
        have : C₂ * L * (a ^ 2)⁻¹ * |t - u| ≤ C₂ * L * (a ^ 3)⁻¹ * |t - u| := by gcongr
        nlinarith [mul_nonneg (mul_nonneg hC₁ h3) htu,
          mul_nonneg (mul_nonneg (mul_nonneg hC₂ hL) h3) hδ0]

/-- **Increase of the Volterra integral in the terminal time**: for `g ≥ 0` on `[0, t]`,
interval integrable there, and `0 ≤ t₀ ≤ t`, `∫₀^{t₀} (t₀ - s) g ≤ ∫₀ᵗ (t - s) g`. -/
theorem intervalIntegral_mul_sub_le_of_le {g : ℝ → ℝ} {t₀ t : ℝ} (h0 : 0 ≤ t₀) (h : t₀ ≤ t)
    (hg : ∀ s ∈ Icc 0 t, 0 ≤ g s) (hi : IntervalIntegrable g volume 0 t) :
    ∫ s in (0 : ℝ)..t₀, (t₀ - s) * g s ≤ ∫ s in (0 : ℝ)..t, (t - s) * g s := by
  have hI : ∀ c : ℝ, ∀ x y : ℝ, x ∈ Icc 0 t → y ∈ Icc 0 t →
      IntervalIntegrable (fun s => (c - s) * g s) volume x y := fun c x y hx hy =>
    ((hi.mono_set (by
      rw [uIcc_of_le (h0.trans h)]
      exact uIcc_subset_Icc hx hy)).continuousOn_mul (by fun_prop))
  have hx0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, h0.trans h⟩
  have hxt₀ : t₀ ∈ Icc 0 t := ⟨h0, h⟩
  have hxt : t ∈ Icc 0 t := ⟨h0.trans h, le_rfl⟩
  calc ∫ s in (0 : ℝ)..t₀, (t₀ - s) * g s ≤ ∫ s in (0 : ℝ)..t₀, (t - s) * g s := by
        refine intervalIntegral.integral_mono_on h0 (hI _ _ _ hx0 hxt₀) (hI _ _ _ hx0 hxt₀)
          fun s hs => mul_le_mul_of_nonneg_right (by linarith) (hg s ⟨hs.1, hs.2.trans h⟩)
    _ ≤ (∫ s in (0 : ℝ)..t₀, (t - s) * g s) + ∫ s in t₀..t, (t - s) * g s := by
        refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg h fun s hs => ?_)
        exact mul_nonneg (by linarith [hs.2]) (hg s ⟨h0.trans hs.1, hs.2⟩)
    _ = ∫ s in (0 : ℝ)..t, (t - s) * g s :=
        intervalIntegral.integral_add_adjacent_intervals (hI _ _ _ hx0 hxt₀) (hI _ _ _ hxt₀ hxt)

end TerminalFieldCoulomb.Cube
