import Mathlib
import TerminalFieldCoulomb.Frozen.IsC1VlasovPoissonSolution
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Potential.ZetaRegularized
import TerminalFieldCoulomb.Potential.Integrability
import TerminalFieldCoulomb.Comparison.KernelLp
import TerminalFieldCoulomb.Prep.InitialExcessAux
import TerminalFieldCoulomb.Prescribed.FieldRegularity
import TerminalFieldCoulomb.Comparison.Instances

/-!
# `pres_far_field` (supporting estimate, the manuscript): `|(K_a - K) * ρ_t| ≤ C_T a²`

By oddness `∫ K_L = 0`, the support of `K_L = K - K_a` in `B_a`, `|K_L| ≤ |x|⁻²` and the uniform
spatial Lipschitz bound of `ρ_t` (from `vp_regularity`'s `C¹` bounded-support structure),
`|(K_L*ρ_t)(x)| ≤ Λ ∫_{|z|<a} |z|⁻¹ dz = 2π Λ a²`.
-/

namespace TerminalFieldCoulomb.Comparison

open MeasureTheory Set
open TerminalFieldCoulomb.Potential
open TerminalFieldCoulomb.Prep (maj_half maj_one measurable_localMajorant)

section Kernel

variable {ψ : Space → ℝ}

theorem coulombForce_neg (z : Space) : coulombForce (-z) = -coulombForce z := by
  simp [coulombForce, norm_neg]

theorem kernelSmooth_neg (hψ : IsRadialMollifier ψ) (a : ℝ) (z : Space) :
    kernelSmooth ψ a (-z) = -kernelSmooth ψ a z := by
  unfold kernelSmooth
  have h := integral_neg_eq_self (fun y : Space => mollScale ψ a y • coulombForce (-z - y))
    (volume : Measure Space)
  rw [← h, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [hψ.mollScale_radial (-y) y (norm_neg y), show -z - -y = -(z - y) by abel, coulombForce_neg,
    smul_neg]

theorem kernelLocal_neg (hψ : IsRadialMollifier ψ) (a : ℝ) (z : Space) :
    kernelLocal ψ a (-z) = -kernelLocal ψ a z := by
  unfold kernelLocal
  rw [coulombForce_neg, kernelSmooth_neg hψ, neg_sub_neg]
  abel

/-- `K_L` is dominated by the integrable `|z|⁻² 1_{|z|<a}`. -/
theorem integrable_kernelLocal (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) :
    Integrable (kernelLocal ψ a) := by
  have hm : Measurable (kernelLocal ψ a) := (kernelLocal_hyp hψ ha).1
  refine Integrable.mono' (integrable_localMajorant (a := a) (p := 1) (by norm_num)) hm.aestronglyMeasurable ?_
  have hae : ∀ᵐ x : Space, x ≠ 0 := by
    have := (Set.countable_singleton (0 : Space)).ae_notMem (volume : Measure Space)
    filter_upwards [this] with x hx using hx
  filter_upwards [hae] with x hx
  have h := hψ.norm_kernelLocal_le_indicator ha hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  by_cases hxa : ‖x‖ < a
  · simp only [hxa, ite_true] at h
    rw [maj_one _ hx0 a hxa]; exact h
  · simp only [hxa, ite_false] at h
    have := localMajorant_nonneg a 1 ‖x‖
    linarith [norm_nonneg (kernelLocal ψ a x)]

theorem integral_kernelLocal (hψ : IsRadialMollifier ψ) (a : ℝ) :
    ∫ z, kernelLocal ψ a z = 0 := by
  have h := integral_neg_eq_self (fun z : Space => kernelLocal ψ a z) (volume : Measure Space)
  simp only [kernelLocal_neg hψ, integral_neg] at h
  have h2 : (-∫ z, kernelLocal ψ a z) = ∫ z, kernelLocal ψ a z := h
  have : ∫ z, kernelLocal ψ a z = (0 : Space) := by
    have h3 : (2 : ℝ) • (∫ z, kernelLocal ψ a z) = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h2]; simp
    simpa using h3
  exact this

/-- Abstract far-field bound: for `ρ` with `|ρ y - ρ y'| ≤ Λ ‖y - y'‖`,
`‖∫ ρ(y) (K_a - K)(x - y) dy‖ ≤ 2π Λ a²`. -/
theorem far_field_abstract (hψ : IsRadialMollifier ψ) {a : ℝ} (ha : 0 < a) {ρ : Space → ℝ}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hρ : ∀ y y', |ρ y - ρ y'| ≤ Λ * ‖y - y'‖) (x : Space) :
    ‖∫ y, ρ y • (kernelSmooth ψ a (x - y) - coulombForce (x - y))‖ ≤ Λ * (2 * Real.pi * a ^ 2) := by
  have hcont : Continuous ρ := by
    have : LipschitzWith ⟨Λ, hΛ⟩ ρ := LipschitzWith.of_dist_le_mul fun y y' => by
      have := hρ y y'
      simp only [Real.dist_eq, dist_eq_norm]
      exact this
    exact this.continuous
  have hKLm : Measurable (kernelLocal ψ a) := (kernelLocal_hyp hψ ha).1
  have hKLint := integrable_kernelLocal hψ ha
  -- Step 1: change of variables
  have h1 : ∫ y, ρ y • (kernelSmooth ψ a (x - y) - coulombForce (x - y)) =
      ∫ z, ρ (x - z) • (kernelSmooth ψ a z - coulombForce z) := by
    have := integral_sub_left_eq_self
      (fun z : Space => ρ (x - z) • (kernelSmooth ψ a z - coulombForce z)) volume x
    simpa only [sub_sub_cancel] using this
  -- Step 2: split off the mean-zero part
  set F : Space → Space := fun z => (ρ (x - z) - ρ x) • kernelLocal ψ a z with hF
  have hmaj_int : Integrable (fun z : Space => Λ * localMajorant a (1 / 2) ‖z‖) :=
    (integrable_localMajorant (a := a) (p := 1 / 2) (by norm_num)).const_mul Λ
  have hFbound : ∀ᵐ z : Space, ‖F z‖ ≤ Λ * localMajorant a (1 / 2) ‖z‖ := by
    have hae : ∀ᵐ z : Space, z ≠ 0 := by
      have := (Set.countable_singleton (0 : Space)).ae_notMem (volume : Measure Space)
      filter_upwards [this] with x hx using hx
    filter_upwards [hae] with z hz
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hk := hψ.norm_kernelLocal_le_indicator ha hz
    have hl : |ρ (x - z) - ρ x| ≤ Λ * ‖z‖ := by
      have := hρ (x - z) x
      simpa using this
    rw [hF]; simp only
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hza : ‖z‖ < a
    · simp only [hza, ite_true] at hk
      rw [maj_half _ hz0 a hza]
      calc |ρ (x - z) - ρ x| * ‖kernelLocal ψ a z‖ ≤ (Λ * ‖z‖) * (‖z‖ ^ 2)⁻¹ :=
            mul_le_mul hl hk (norm_nonneg _) (by positivity)
        _ = Λ * ‖z‖⁻¹ := by field_simp
    · simp only [hza, ite_false] at hk
      have : ‖kernelLocal ψ a z‖ = 0 := le_antisymm hk (norm_nonneg _)
      rw [this, mul_zero]
      have := localMajorant_nonneg a (1 / 2) ‖z‖
      positivity
  have hFint : Integrable F := by
    refine Integrable.mono' hmaj_int ?_ hFbound
    exact (((hcont.comp (continuous_const.sub continuous_id)).sub continuous_const).measurable.smul hKLm).aestronglyMeasurable
  have hsplit : ∫ z, ρ (x - z) • (kernelSmooth ψ a z - coulombForce z) = -∫ z, F z := by
    have e : ∀ z : Space, ρ (x - z) • (kernelSmooth ψ a z - coulombForce z) =
        -(F z + ρ x • kernelLocal ψ a z) := by
      intro z
      simp only [hF, kernelLocal, sub_smul, smul_sub]
      abel
    simp_rw [e]
    have hadd := integral_add hFint (hKLint.smul (ρ x))
    simp only [Pi.smul_apply] at hadd
    rw [integral_neg, hadd, integral_smul, integral_kernelLocal hψ, smul_zero, add_zero]
  rw [h1, hsplit, norm_neg]
  calc ‖∫ z, F z‖ ≤ ∫ z, Λ * localMajorant a (1 / 2) ‖z‖ :=
        norm_integral_le_of_norm_le hmaj_int hFbound
    _ = Λ * (2 * Real.pi * a ^ 2) := by
        rw [integral_const_mul, integral_localMajorant ha (by norm_num)]
        have e : (3 - 2 * (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
        rw [e, Real.rpow_natCast]
        push_cast; ring

end Kernel

section Main

variable {ψ : Space → ℝ} {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}

/-- **`pres_far_field`** (manuscript the corresponding source passage): for a `C¹` Vlasov-Poisson solution (`c = 1`) with
locally bounded support, a radial mollifier `ψ` and any horizon `T`, there is `C_T ≥ 0` (depending
only on `f`, `T`, not on `a`, `t`, `x`) with
`|(K_a - K) * ρ_t (x)| ≤ C_T a²` for all `a > 0`, `t ∈ [0, T]`, `x`.  Here
`((K_a - K) * ρ_t)(x) = ∫ ρ_t(y) (K_a - K)(x - y) dy`, `K_a = kernelSmooth ψ a`, `K = coulombForce`. -/
theorem pres_far_field (hψ : IsRadialMollifier ψ) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) (T : ℝ) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ a : ℝ, 0 < a → ∀ t ∈ Icc 0 T, ∀ x : Space,
      ‖∫ y, spatialDensity f t y • (kernelSmooth ψ a (x - y) - coulombForce (x - y))‖ ≤
        C_T * a ^ 2 := by
  obtain ⟨R, -, hB⟩ := Prescribed.exists_isC1Bounded hf hfs T
  obtain ⟨Λ, hΛ⟩ := Glassey.Analytic.density_lipschitz (Glassey.IsC1Bounded.toAnalytic hB)
  refine ⟨max Λ 0 * (2 * Real.pi), by positivity, fun a ha t ht x => ?_⟩
  have := far_field_abstract hψ ha (ρ := spatialDensity f t) (Λ := max Λ 0) (le_max_right _ _)
    (fun y y' => by
      refine (hΛ t ht y y').trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) x
  calc _ ≤ max Λ 0 * (2 * Real.pi * a ^ 2) := this
    _ = _ := by ring

/-- The same bound in the form `K_a * ρ_t - K * ρ_t` (`K * ρ_t = coulombField f t`). -/
theorem pres_far_field' (hψ : IsRadialMollifier ψ) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) (T : ℝ) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ a : ℝ, 0 < a → ∀ t ∈ Icc 0 T, ∀ x : Space,
      ‖(∫ y, spatialDensity f t y • kernelSmooth ψ a (x - y)) - coulombField f t x‖ ≤
        C_T * a ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := pres_far_field hψ hf hfs T
  refine ⟨C, hC0, fun a ha t ht x => ?_⟩
  obtain ⟨R, -, hB⟩ := Prescribed.exists_isC1Bounded hf hfs T
  have hA := Glassey.IsC1Bounded.toAnalytic hB
  obtain ⟨Λ, hΛ⟩ := Glassey.Analytic.density_lipschitz hA
  have hρc : Continuous (spatialDensity f t) := by
    have : LipschitzWith ⟨max Λ 0, le_max_right _ _⟩ (spatialDensity f t) :=
      LipschitzWith.of_dist_le_mul fun y y' => by
        have := (hΛ t ht y y').trans (mul_le_mul_of_nonneg_right (le_max_left Λ 0) (norm_nonneg _))
        simp only [Real.dist_eq, dist_eq_norm]; exact this
    exact this.continuous
  have hKa : Continuous fun y : Space => kernelSmooth ψ a (x - y) :=
    (hψ.contDiff_kernelSmooth ha).continuous.comp (continuous_const.sub continuous_id)
  have hint1 : Integrable fun y => spatialDensity f t y • kernelSmooth ψ a (x - y) := by
    refine (hρc.smul hKa).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) fun y hy => ?_
    have : spatialDensity f t y = 0 := by
      by_contra hne
      exact hy (by simpa using Glassey.Analytic.density_support hA ht hne)
    simp [this]
  have hint2 := hf.2.2.2.1 t ht.1 x
  have := hC a ha t ht x
  have e : (∫ y, spatialDensity f t y • kernelSmooth ψ a (x - y)) - coulombField f t x =
      ∫ y, spatialDensity f t y • (kernelSmooth ψ a (x - y) - coulombForce (x - y)) := by
    simp only [smul_sub]
    rw [integral_sub hint1 hint2]
    rfl
  rw [e]; exact this

end Main

end TerminalFieldCoulomb.Comparison
