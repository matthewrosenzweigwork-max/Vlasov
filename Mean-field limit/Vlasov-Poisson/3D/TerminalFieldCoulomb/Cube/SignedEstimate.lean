import Mathlib
import TerminalFieldCoulomb.Cube.SignedIdentity
import TerminalFieldCoulomb.Comparison.FarField
import TerminalFieldCoulomb.Potential.SelfConvolution

/-!
# The deterministic Jensen/Hölder step of `cube_signed_estimate` (manuscript the corresponding source passage)

With `D_s = (K * φ_a) * (μ_s^x - ρ_s)` (the corresponding source passage, `cubeSignedD`), the identity of
`Cube/SignedIdentity`, `|cᵢ| ≤ |unclipped argument|` (the corresponding source passage), Jensen against the probability
density `φ_a(Xᵢ - ·)` and `A_{s,s} = φ_a * μ_s^x ≤ 2C₁` give (the corresponding source passage)

  `(N⁻¹ ∑ᵢ |cᵢ|^p)^{1/p} ≤ (2C₁)^{1/p} ‖D_s‖_p + C a²`.

The occupation bound `A_{s,s} ≤ 2C₁` is a hypothesis of these helpers only (it is supplied at
nonexceptional `s` by `cube_occupation`); the `cube_signed_estimate` is not claimed here.
`‖D_s‖_p` is `eLpNorm D_s p` (Euclidean norm of the vector field), so no finiteness is assumed.

* `cubeSignedD`: `D = (K * φ_a) * (μ^x - ρ)`;
* `cube_signed_jensen`: `|φ_a * D (z)|^p ≤ ∫ φ_a(y) |D(z - y)|^p dy`;
* `cube_signed_occupation_sum`: `N⁻¹ ∑ᵢ |φ_a * D (Xᵢ)|^p ≤ 2C₁ ∫ |D|^p`;
* `cube_signed_estimate_core`: the estimate with an abstract far-field bound `B`;
* `cube_signed_estimate_det`: the estimate for `cᵢ = clipTerm`, `E = coulombField f`,
  `ρ_s = spatialDensity f s`, with `C` from `pres_far_field` chosen before `a, s, b, N, x, p, C₁`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy

variable {φ ψ : Space → ℝ}

/-- `D = (K * φ_a) * (μ^x - ρ)` (manuscript the corresponding source passage), with `μ^x = N⁻¹ ∑ⱼ δ_{xⱼ}`. -/
noncomputable def cubeSignedD (φ : Space → ℝ) (a : ℝ) (N : ℕ) (x : Existence.Cfg N)
    (ρ : Space → ℝ) (y : Space) : Space :=
  empSmoothField φ a N x y - ∫ w, ρ w • kernelSmooth φ a (y - w)

theorem continuous_cubeSignedD (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) (N : ℕ)
    (x : Existence.Cfg N) {ρ : Space → ℝ} (hρ : Integrable ρ) :
    Continuous (cubeSignedD φ a N x ρ) := by
  obtain ⟨C, hC0, hC⟩ := norm_kernelSmooth_le hφ ha
  have hKc : Continuous (kernelSmooth φ a) := (hφ.contDiff_kernelSmooth ha).continuous
  unfold cubeSignedD empSmoothField
  refine ((continuous_finsetSum _ fun j _ =>
    hKc.comp (continuous_id.sub continuous_const)).const_smul ((N : ℝ)⁻¹)).sub ?_
  refine continuous_of_dominated (bound := fun w => ‖ρ w‖ * C)
    (fun y => hρ.aestronglyMeasurable.smul
      (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun y => Eventually.of_forall fun w => ?_) (hρ.norm.mul_const C)
    (Eventually.of_forall fun w => ((hKc.comp (continuous_id.sub continuous_const)).const_smul
      (ρ w)))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

/-- Jensen against the probability density `φ_a`: `|φ_a * D (z)|^p ≤ ∫ φ_a(y) |D(z - y)|^p dy`. -/
theorem cube_signed_jensen (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) {D : Space → Space}
    (hD : AEStronglyMeasurable D) {p : ℝ} (hp : 1 ≤ p) (z : Space) :
    ‖∫ y, mollScale φ a y • D (z - y)‖ₑ ^ p ≤
      ∫⁻ y, ENNReal.ofReal (mollScale φ a y) * ‖D (z - y)‖ₑ ^ p := by
  set f := mollScale φ a with hf
  have hf0 : ∀ y, 0 ≤ f y := hφ.mollScale_nonneg ha
  have hfm : Measurable fun y => ENNReal.ofReal (f y) :=
    ENNReal.measurable_ofReal.comp (hφ.continuous_mollScale a).measurable
  set ν : Measure Space := volume.withDensity fun y => ENNReal.ofReal (f y) with hν
  have : IsProbabilityMeasure ν := by
    constructor
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hφ.integrable_mollScale ha)
        (Eventually.of_forall hf0), hφ.integral_mollScale ha, ENNReal.ofReal_one]
  set g : Space → Space := fun y => D (z - y) with hg
  have hgm : AEStronglyMeasurable g volume :=
    hD.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume z)
  have hgν : AEStronglyMeasurable g ν := hgm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hint : ∀ q : ℝ, ∫⁻ y, ‖g y‖ₑ ^ q ∂ν =
      ∫⁻ y, ENNReal.ofReal (f y) * ‖g y‖ₑ ^ q := fun q => by
    rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hfm.aemeasurable
      (hgm.enorm.pow_const q)]
    rfl
  have h1 : ‖∫ y, f y • g y‖ₑ ≤ ∫⁻ y, ‖g y‖ₑ ∂ν := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    have := hint 1
    simp only [ENNReal.rpow_one] at this
    rw [this]
    congr 1; funext y
    rw [enorm_smul, Real.enorm_of_nonneg (hf0 y)]
  have h2 := eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hp ν hgν
  simp only [eLpNorm', ENNReal.rpow_one, div_one] at h2
  have hp0 : 0 < p := one_pos.trans_le hp
  calc ‖∫ y, f y • g y‖ₑ ^ p ≤ ((∫⁻ y, ‖g y‖ₑ ^ p ∂ν) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow (h1.trans h2) hp0.le
    _ = ∫⁻ y, ‖g y‖ₑ ^ p ∂ν := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ = _ := hint p

/-- Summing Jensen over the particles against `A_{s,s} = φ_a * μ^x ≤ 2C₁` (the corresponding source passage):
`N⁻¹ ∑ᵢ |φ_a * D (xᵢ)|^p ≤ 2C₁ ∫ |D|^p`. -/
theorem cube_signed_occupation_sum (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) (N : ℕ)
    (x : Existence.Cfg N) {D : Space → Space} (hD : AEStronglyMeasurable D) {p : ℝ}
    (hp : 1 ≤ p) {C₁ : ℝ} (hA : ∀ y, (N : ℝ)⁻¹ * ∑ i, mollScale φ a (y - x i) ≤ 2 * C₁) :
    (N : ℝ≥0∞)⁻¹ * ∑ i, ‖∫ y, mollScale φ a y • D (x i - y)‖ₑ ^ p ≤
      ENNReal.ofReal (2 * C₁) * ∫⁻ y, ‖D y‖ₑ ^ p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h0 := hφ.mollScale_nonneg ha
  have hm : ∀ i, AEMeasurable
      (fun y => ENNReal.ofReal (mollScale φ a (y - x i)) * ‖D y‖ₑ ^ p) := fun i =>
    (ENNReal.measurable_ofReal.comp ((hφ.continuous_mollScale a).comp
      (continuous_id.sub continuous_const)).measurable).aemeasurable.mul
      (hD.enorm.pow_const p)
  have step : ∀ i, ‖∫ y, mollScale φ a y • D (x i - y)‖ₑ ^ p ≤
      ∫⁻ y, ENNReal.ofReal (mollScale φ a (y - x i)) * ‖D y‖ₑ ^ p := by
    intro i
    refine (cube_signed_jensen hφ ha hD hp (x i)).trans (le_of_eq ?_)
    rw [← lintegral_sub_left_eq_self
      (fun y => ENNReal.ofReal (mollScale φ a (y - x i)) * ‖D y‖ₑ ^ p) (x i)]
    congr 1
    funext y
    rw [show x i - y - x i = -y by abel,
      hφ.mollScale_radial (-y) y (norm_neg y)]
  have hNinv : (N : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hN.ne')
  calc (N : ℝ≥0∞)⁻¹ * ∑ i, ‖∫ y, mollScale φ a y • D (x i - y)‖ₑ ^ p
      ≤ (N : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ y, ENNReal.ofReal (mollScale φ a (y - x i)) * ‖D y‖ₑ ^ p := by
        gcongr with i
        exact step i
    _ = ∫⁻ y, ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, mollScale φ a (y - x i)) * ‖D y‖ₑ ^ p := by
        rw [← lintegral_finsetSum' _ fun i _ => hm i, ← lintegral_const_mul' _ _ hNinv]
        congr 1
        funext y
        rw [← Finset.sum_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun i _ => h0 _),
          ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast]
    _ ≤ ∫⁻ y, ENNReal.ofReal (2 * C₁) * ‖D y‖ₑ ^ p :=
        lintegral_mono fun y => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hA y)) _
    _ = ENNReal.ofReal (2 * C₁) * ∫⁻ y, ‖D y‖ₑ ^ p :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The deterministic estimate of `cube_signed_estimate` (the corresponding source passage) with an abstract uniform
far-field bound `B` for `(K * ψ_a - K) * ρ`: if `|cᵢ|` is at most the unclipped argument and
`φ_a * μ^x ≤ 2C₁`, then `(N⁻¹ ∑ᵢ |cᵢ|^p)^{1/p} ≤ (2C₁)^{1/p} ‖D‖_p + B`. -/
theorem cube_signed_estimate_core (hφ : IsRadialMollifier φ)
    (hψφ : ∀ x, ψ x = ∫ y, φ y * φ (x - y)) {a : ℝ} (ha : 0 < a) (N : ℕ)
    (x : Existence.Cfg N) {ρ : Space → ℝ} (hρ : Integrable ρ) {M : ℝ}
    (hM : ∀ᵐ y, |ρ y| ≤ M) (c : Fin N → Space)
    (hc : ∀ i, ‖c i‖ ≤ ‖empSmoothField ψ a N x (x i) - ∫ y, ρ y • coulombForce (x i - y)‖)
    {B : ℝ} (hB : ∀ z, ‖∫ y, ρ y • (kernelSmooth ψ a (z - y) - coulombForce (z - y))‖ ≤ B)
    {p : ℝ} (hp : 1 ≤ p) {C₁ : ℝ}
    (hA : ∀ y, (N : ℝ)⁻¹ * ∑ i, mollScale φ a (y - x i) ≤ 2 * C₁) :
    ENNReal.ofReal (((N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p) ^ (1 / p)) ≤
      ENNReal.ofReal ((2 * C₁) ^ (1 / p)) *
        eLpNorm (cubeSignedD φ a N x ρ) (ENNReal.ofReal p) volume + ENNReal.ofReal B := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hp1 : 0 ≤ 1 / p := by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [CharP.cast_eq_zero, inv_zero, zero_mul]
    rw [Real.zero_rpow (one_div_pos.2 hp0).ne', ENNReal.ofReal_zero]
    exact bot_le
  set D := cubeSignedD φ a N x ρ with hDdef
  have hDc : Continuous D := continuous_cubeSignedD hφ ha N x hρ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hC₁ : 0 ≤ 2 * C₁ := (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => hφ.mollScale_nonneg ha _)).trans (hA 0)
  set G : Fin N → Space := fun i => ∫ y, mollScale φ a y • D (x i - y) with hG
  have hcG : ∀ i, ‖c i‖ ≤ ‖G i‖ + B := by
    intro i
    refine (hc i).trans ?_
    rw [cube_signed_identity hφ hψφ ha N x hρ hM (x i)]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hB _))
  set ν : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • Measure.count with hν
  have hsum : ∀ h : Fin N → ℝ≥0∞, ∫⁻ i, h i ∂ν = (N : ℝ≥0∞)⁻¹ * ∑ i, h i := by
    intro h
    rw [hν, lintegral_smul_measure, lintegral_fintype]
    simp
  have hν1 : ν univ = 1 := by
    rw [hν, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_cast
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)
  have hmeas : ∀ g : Fin N → ℝ, AEStronglyMeasurable g ν := fun g =>
    (measurable_of_finite g).aestronglyMeasurable
  -- left-hand side as an `L^p(ν)` norm
  have hL : ENNReal.ofReal (((N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p) ^ (1 / p)) =
      eLpNorm' (fun i => ‖c i‖) p ν := by
    rw [eLpNorm', hsum, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    congr 3
    funext i
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, enorm_norm,
      ofReal_norm]
  have hmono : eLpNorm' (fun i => ‖c i‖) p ν ≤ eLpNorm' (fun i => ‖G i‖ + B) p ν := by
    unfold eLpNorm'
    gcongr with i
    rw [← ofReal_norm, ← ofReal_norm, norm_norm,
      Real.norm_of_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hcG i)
  have hadd := eLpNorm'_add_le (μ := ν) (q := p) (hmeas fun i => ‖G i‖) (hmeas fun _ => B) hp
  have hconst : eLpNorm' (fun _ : Fin N => B) p ν = ENNReal.ofReal B := by
    rw [eLpNorm'_const B hp0, hν1, ENNReal.one_rpow, mul_one, ← ofReal_norm,
      Real.norm_of_nonneg hB0]
  have hGp : eLpNorm' (fun i => ‖G i‖) p ν ≤
      ENNReal.ofReal ((2 * C₁) ^ (1 / p)) * eLpNorm D (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_eLpNorm' (by simpa using hp0) ENNReal.ofReal_ne_top hDc.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, eLpNorm', eLpNorm', hsum,
      ← ENNReal.ofReal_rpow_of_nonneg hC₁ hp1, ← ENNReal.mul_rpow_of_nonneg _ _ hp1]
    refine ENNReal.rpow_le_rpow ?_ hp1
    simpa only [enorm_norm] using
      cube_signed_occupation_sum hφ ha N x hDc.aestronglyMeasurable hp hA
  rw [hL]
  calc eLpNorm' (fun i => ‖c i‖) p ν ≤ eLpNorm' (fun i => ‖G i‖ + B) p ν := hmono
    _ ≤ eLpNorm' (fun i => ‖G i‖) p ν + eLpNorm' (fun _ : Fin N => B) p ν := hadd
    _ ≤ _ := by rw [hconst]; gcongr

section Field

variable {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}

/-- For a `C¹` Vlasov–Poisson solution with locally bounded support, `ρ_t` is continuous with
compact support for `t ∈ [0, T]` (the argument of `pres_far_field'`). -/
theorem continuous_hasCompactSupport_spatialDensity_of_vp
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) {T t : ℝ}
    (ht : t ∈ Icc 0 T) :
    Continuous (spatialDensity f t) ∧ HasCompactSupport (spatialDensity f t) := by
  obtain ⟨R, -, hB⟩ := Prescribed.exists_isC1Bounded hf hfs T
  have hA := Glassey.IsC1Bounded.toAnalytic hB
  obtain ⟨Λ, hΛ⟩ := Glassey.Analytic.density_lipschitz hA
  refine ⟨?_, ?_⟩
  · have : LipschitzWith ⟨max Λ 0, le_max_right _ _⟩ (spatialDensity f t) :=
      LipschitzWith.of_dist_le_mul fun y y' => by
        have := (hΛ t ht y y').trans
          (mul_le_mul_of_nonneg_right (le_max_left Λ 0) (norm_nonneg _))
        simp only [dist_eq_norm]; exact this
    exact this.continuous
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) fun y hy => ?_
    by_contra hne
    exact hy (by simpa using Glassey.Analytic.density_support hA ht hne)

/-- `ρ_t ∈ L¹` for `t ∈ [0, T]`. -/
theorem integrable_spatialDensity_of_vp (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (spatialDensity f t) := by
  obtain ⟨hc, hcs⟩ := continuous_hasCompactSupport_spatialDensity_of_vp hf hfs ht
  exact hc.integrable_of_hasCompactSupport hcs

/-- `ρ_t` is bounded for `t ∈ [0, T]`. -/
theorem exists_bound_spatialDensity_of_vp (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ M, ∀ y, |spatialDensity f t y| ≤ M := by
  obtain ⟨hc, hcs⟩ := continuous_hasCompactSupport_spatialDensity_of_vp hf hfs ht
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨M, fun y => by simpa using hM y⟩

/-- **Deterministic part of `cube_signed_estimate`** (manuscript the corresponding source passage), for the source data:
`φ` a radial mollifier supported in `B_{1/2}`, `ψ = φ * φ` (`selfConv`), the clipped terms
`cᵢ = clipTerm ψ ξ a b E N s x i` with `E = coulombField f` (`f` the Vlasov–Poisson solution),
and `D_s = cubeSignedD φ a N x ρ_s`.  The constant `C` (from `pres_far_field`) is chosen before
`a, s, b, N, x, p, C₁`.  The occupation bound `A_{s,s} = φ_a * μ_s^x ≤ 2C₁` at the given `s` is a
hypothesis here; `cube_occupation` supplies it at nonexceptional `s`. -/
theorem cube_signed_estimate_det (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ closedBall (0 : Space) (1 / 2)) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ s ∈ Icc 0 T, ∀ (b : ℝ → ℝ) (N : ℕ)
      (x : Existence.Cfg N) (p : ℝ), 1 ≤ p → ∀ C₁ : ℝ,
      (∀ y, (N : ℝ)⁻¹ * ∑ i, mollScale φ a (y - x i) ≤ 2 * C₁) →
      ENNReal.ofReal (((N : ℝ)⁻¹ *
          ∑ i, ‖clipTerm (selfConv φ) ξ a b (coulombField f) N s x i‖ ^ p) ^ (1 / p)) ≤
        ENNReal.ofReal ((2 * C₁) ^ (1 / p)) *
          eLpNorm (cubeSignedD φ a N x (spatialDensity f s)) (ENNReal.ofReal p) volume +
          ENNReal.ofReal (C * a ^ 2) := by
  have hψ : IsRadialMollifier (selfConv φ) :=
    isRadialMollifier_selfConv hφ.smooth hφ.radial hφ.nonneg hφ.integral_eq_one hφs
  obtain ⟨C, hC0, hC⟩ := Comparison.pres_far_field hψ hf hfs T
  refine ⟨C, hC0, fun a ha s hs b N x p hp C₁ hA => ?_⟩
  obtain ⟨M, hM⟩ := exists_bound_spatialDensity_of_vp hf hfs hs
  exact cube_signed_estimate_core hφ (selfConv_apply φ) ha N x
    (integrable_spatialDensity_of_vp hf hfs hs) (Eventually.of_forall hM)
    (fun i => clipTerm (selfConv φ) ξ a b (coulombField f) N s x i)
    (fun i => norm_clip_le hξ (b s) _) (fun z => hC a ha s hs z) hp hA

end Field

end TerminalFieldCoulomb.Cube
