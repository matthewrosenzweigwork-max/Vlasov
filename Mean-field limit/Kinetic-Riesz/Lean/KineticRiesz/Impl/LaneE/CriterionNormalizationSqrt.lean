module

public import KineticRiesz.Impl.LaneE.CriterionNormalizationBasic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Measure

/-!
# prop:criterion #normalization: square roots along segments (l.1083-1086)

The source's step "replace `√f` by `√(f+ε) - √ε`": from `|∇g| ≤ G √W √g`,
`|√g(p) - √g(q)| ≤ (G/2) |p - q| ∫₀¹ √W(q + τ(p-q)) dτ`, hence, by Jensen on `[0,1]`,
`(√g(p) - √g(q))² ≤ (G/2)² |p - q|² ∫₀¹ W(q + τ(p-q)) dτ`.
Also the two changes of variables used with it: velocity rescaling and the free shear.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneE.Criterion

open KineticRiesz

variable {d : ℕ}

/-- Jensen on `[0,1]`: `(∫₀¹ h)² ≤ ∫₀¹ h²`. -/
theorem sq_intervalIntegral_le {h : ℝ → ℝ} (hc : Continuous h) :
    (∫ τ in (0 : ℝ)..1, h τ) ^ 2 ≤ ∫ τ in (0 : ℝ)..1, h τ ^ 2 := by
  set m := ∫ τ in (0 : ℝ)..1, h τ with hm
  have h0 : 0 ≤ ∫ τ in (0 : ℝ)..1, (h τ - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun τ _ => sq_nonneg _
  have e : (fun τ => (h τ - m) ^ 2) = fun τ => (h τ ^ 2 - 2 * m * h τ) + m ^ 2 := by
    funext τ; ring
  have i1 : IntervalIntegrable (fun τ => h τ ^ 2) volume 0 1 := (hc.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun τ => 2 * m * h τ) volume 0 1 :=
    (continuous_const.mul hc).intervalIntegrable _ _
  rw [e, intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
    intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, ← hm] at h0
  simp only [sub_zero, smul_eq_mul, one_mul] at h0
  nlinarith

/-- l.1083-1086: the `√(f+ε)` argument along the segment `[q, p]`. -/
theorem abs_sqrt_sub_sqrt_le {g W : Phase d → ℝ} (hg : ContDiff ℝ 1 g) (hnn : ∀ z, 0 ≤ g z)
    (hW : Continuous W) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ z, ‖fderiv ℝ g z‖ ≤ G * Real.sqrt (W z) * Real.sqrt (g z)) (p q : Phase d) :
    |Real.sqrt (g p) - Real.sqrt (g q)| ≤
      G / 2 * ‖p - q‖ * ∫ τ in (0 : ℝ)..1, Real.sqrt (W (q + τ • (p - q))) := by
  set γ : ℝ → Phase d := fun τ => q + τ • (p - q) with hγdef
  have hγ : ∀ τ, HasDerivAt γ (p - q) τ := fun τ => by
    have h1 : HasDerivAt (fun τ : ℝ => τ • (p - q)) (p - q) τ := by
      simpa using (hasDerivAt_id τ).smul_const (p - q)
    exact h1.const_add q
  have hγc : Continuous γ := by fun_prop
  have hgd : ∀ τ, HasDerivAt (fun τ => g (γ τ)) (fderiv ℝ g (γ τ) (p - q)) τ := fun τ =>
    ((hg.differentiable one_ne_zero) (γ τ)).hasFDerivAt.comp_hasDerivAt τ (hγ τ)
  set bnd : ℝ → ℝ := fun τ => G / 2 * ‖p - q‖ * Real.sqrt (W (γ τ)) with hbnd
  have hbc : Continuous bnd := continuous_const.mul (Real.continuous_sqrt.comp (hW.comp hγc))
  have key : ∀ ε : ℝ, 0 < ε →
      |Real.sqrt (g p + ε) - Real.sqrt (g q + ε)| ≤ ∫ τ in (0 : ℝ)..1, bnd τ := by
    intro ε hε
    have hpos : ∀ τ, 0 < g (γ τ) + ε := fun τ => add_pos_of_nonneg_of_pos (hnn _) hε
    set φ' : ℝ → ℝ := fun τ => fderiv ℝ g (γ τ) (p - q) / (2 * Real.sqrt (g (γ τ) + ε))
    have hφ : ∀ τ, HasDerivAt (fun τ => Real.sqrt (g (γ τ) + ε)) (φ' τ) τ := fun τ =>
      ((hgd τ).add_const ε).sqrt (hpos τ).ne'
    have hφc : Continuous φ' := by
      refine Continuous.div ?_ ?_ fun τ => (mul_pos two_pos (Real.sqrt_pos.2 (hpos τ))).ne'
      · exact ((hg.continuous_fderiv one_ne_zero).comp hγc).clm_apply continuous_const
      · exact continuous_const.mul (Real.continuous_sqrt.comp
          (((hg.continuous).comp hγc).add continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hφ τ)
      (hφc.intervalIntegrable 0 1)
    have hγ1 : γ 1 = p := by simp [hγdef]
    have hγ0 : γ 0 = q := by simp [hγdef]
    simp only [hγ1, hγ0] at hftc
    rw [← hftc, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun τ _ => ?_) (hbc.intervalIntegrable 0 1)
    have hs : 0 < Real.sqrt (g (γ τ) + ε) := Real.sqrt_pos.2 (hpos τ)
    have hsle : Real.sqrt (g (γ τ)) ≤ Real.sqrt (g (γ τ) + ε) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt _),
      div_le_iff₀ (by positivity)]
    have h1 : |fderiv ℝ g (γ τ) (p - q)| ≤ ‖fderiv ℝ g (γ τ)‖ * ‖p - q‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
    have h2 := hG (γ τ)
    have hW0 : 0 ≤ Real.sqrt (W (γ τ)) := Real.sqrt_nonneg _
    calc |fderiv ℝ g (γ τ) (p - q)| ≤ ‖fderiv ℝ g (γ τ)‖ * ‖p - q‖ := h1
      _ ≤ G * Real.sqrt (W (γ τ)) * Real.sqrt (g (γ τ)) * ‖p - q‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ G * Real.sqrt (W (γ τ)) * Real.sqrt (g (γ τ) + ε) * ‖p - q‖ := by gcongr
      _ = bnd τ * (2 * Real.sqrt (g (γ τ) + ε)) := by rw [hbnd]; ring
  have hlim : Tendsto (fun ε : ℝ => |Real.sqrt (g p + ε) - Real.sqrt (g q + ε)|) (𝓝[>] 0)
      (𝓝 |Real.sqrt (g p) - Real.sqrt (g q)|) := by
    have hc : Continuous fun ε : ℝ => |Real.sqrt (g p + ε) - Real.sqrt (g q + ε)| := by
      fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hle := le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  rwa [hbnd, intervalIntegral.integral_const_mul] at hle

/-- Squared form, after Jensen. -/
theorem sq_sqrt_sub_sqrt_le {g W : Phase d → ℝ} (hg : ContDiff ℝ 1 g) (hnn : ∀ z, 0 ≤ g z)
    (hW : Continuous W) (hW0 : ∀ z, 0 ≤ W z) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ z, ‖fderiv ℝ g z‖ ≤ G * Real.sqrt (W z) * Real.sqrt (g z)) (p q : Phase d) :
    (Real.sqrt (g p) - Real.sqrt (g q)) ^ 2 ≤
      (G / 2) ^ 2 * ‖p - q‖ ^ 2 * ∫ τ in (0 : ℝ)..1, W (q + τ • (p - q)) := by
  have h1 := abs_sqrt_sub_sqrt_le hg hnn hW hG0 hG p q
  have hc : Continuous fun τ : ℝ => Real.sqrt (W (q + τ • (p - q))) := by fun_prop
  have hJ := sq_intervalIntegral_le hc
  have e : (fun τ : ℝ => Real.sqrt (W (q + τ • (p - q))) ^ 2) = fun τ => W (q + τ • (p - q)) := by
    funext τ; exact Real.sq_sqrt (hW0 _)
  rw [e] at hJ
  have hI0 : 0 ≤ ∫ τ in (0 : ℝ)..1, Real.sqrt (W (q + τ • (p - q))) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
  calc (Real.sqrt (g p) - Real.sqrt (g q)) ^ 2 = |Real.sqrt (g p) - Real.sqrt (g q)| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (G / 2 * ‖p - q‖ * ∫ τ in (0 : ℝ)..1, Real.sqrt (W (q + τ • (p - q)))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (G / 2) ^ 2 * ‖p - q‖ ^ 2 * (∫ τ in (0 : ℝ)..1, Real.sqrt (W (q + τ • (p - q)))) ^ 2 := by
        ring
    _ ≤ _ := by gcongr

/-- Lebesgue form: `ofReal (√g p - √g q)² ≤ ofReal ((G/2)² |p-q|²) ∫⁻_{(0,1]} W(q + τ(p-q))`. -/
theorem ofReal_sq_sqrt_sub_sqrt_le {g W : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hnn : ∀ z, 0 ≤ g z) (hW : Continuous W) (hW0 : ∀ z, 0 ≤ W z) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ z, ‖fderiv ℝ g z‖ ≤ G * Real.sqrt (W z) * Real.sqrt (g z)) (p q : Phase d) :
    ENNReal.ofReal ((Real.sqrt (g p) - Real.sqrt (g q)) ^ 2) ≤
      ENNReal.ofReal ((G / 2) ^ 2 * ‖p - q‖ ^ 2) *
        ∫⁻ τ in Ioc (0 : ℝ) 1, ENNReal.ofReal (W (q + τ • (p - q))) := by
  have h := sq_sqrt_sub_sqrt_le hg hnn hW hW0 hG0 hG p q
  have hc : Continuous fun τ : ℝ => W (q + τ • (p - q)) := by fun_prop
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall fun _ => hW0 _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- Velocity rescaling: `∫⁻ F(x, c v) = |c|^{-d} ∫⁻ F` (no measurability needed). -/
theorem lintegral_comp_velScale {c : ℝ} (hc : c ≠ 0) (F : Phase d → ℝ≥0∞) :
    ∫⁻ z, F (velScale c z) = ENNReal.ofReal |(c ^ d)⁻¹| * ∫⁻ z, F z := by
  have h1 : ∫⁻ z, F (velScale c z) =
      ∫⁻ y, F y ∂((volume : Measure (Phase d)).map (velScaleEquiv hc)) :=
    (lintegral_map_equiv F (velScaleEquiv hc)).symm
  rw [h1]
  have h2 : (volume : Measure (Phase d)).map (velScaleEquiv hc) =
      (volume : Measure (Phase d)).map (velScale c) := rfl
  rw [h2, map_velScale_volume hc, lintegral_smul_measure, smul_eq_mul]

/-- The free shear `(x, v) ↦ (x - s v, v)` preserves Lebesgue integrals. -/
theorem lintegral_comp_shear (s : ℝ) {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : Phase d, F (z.1 - s • z.2, z.2) = ∫⁻ z, F z := by
  have hF' : Measurable fun z : Phase d => F (z.1 - s • z.2, z.2) :=
    hF.comp ((measurable_fst.sub (measurable_snd.const_smul s)).prodMk measurable_snd)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hF'.aemeasurable,
    lintegral_prod_symm _ hF.aemeasurable]
  refine lintegral_congr fun v => ?_
  exact lintegral_sub_right_eq_self (fun x => F (x, v)) (s • v)

end KineticRiesz.Impl.LaneE.Criterion
