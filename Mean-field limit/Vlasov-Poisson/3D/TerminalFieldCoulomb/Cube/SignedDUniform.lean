import Mathlib
import TerminalFieldCoulomb.Cube.SignedDMemLp

/-!
# A uniform-in-time bound for `‖D_s‖_p` along a path (for `cube_volterra`, the corresponding source passage)

`D_s = (K * φ_a) * (μ_s^x - ρ_s)` (`cubeSignedD`).  For a fixed sample whose positions
`s ↦ X s` are continuous on `[0, T]`, `sup_{s ∈ [0,T]} ‖D_s‖_p < ∞` for `p ≥ 2`
(`exists_uniform_bound_eLpNorm_cubeSignedD`).  This is the finiteness used tacitly by the source
for the real time integral in `(cube:volterra)` and for its iteration.

* `norm_cubeSignedD_le_explicit`: `‖D(y)‖ ≤ C (2(R+1)/min(a,1))² (1 + ∫|ρ|) (1+|y|)⁻²` with `C`
  depending only on `φ`, whenever `R ≥ 0` bounds the positions and the support of `ρ`
  (the explicit form of `norm_cubeSignedD_le`);
* `integral_norm_spatialDensity_le_unif`: `∫|ρ_s| ≤ M` uniformly for `s ∈ [0,T]`, from the
  uniform support radius and the uniform density bound of the VP solution.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric
open scoped ENNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Hierarchy

variable {φ : Space → ℝ}

/-- **Explicit decay of `D`**: with `C` depending only on `φ`, for every `R ≥ 0` bounding the
positions and the support of `ρ`, `‖D(y)‖ ≤ C (2(R+1)/min(a,1))² (1 + ∫|ρ|) (1+|y|)⁻²`. -/
theorem norm_cubeSignedD_le_explicit (hφ : IsRadialMollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ (N : ℕ) (x : Existence.Cfg N) (ρ : Space → ℝ),
      Integrable ρ → ∀ R : ℝ, 0 ≤ R → (∀ j, ‖x j‖ ≤ R) → (∀ w, ρ w ≠ 0 → ‖w‖ ≤ R) →
      ∀ y, ‖cubeSignedD φ a N x ρ y‖ ≤
        C * (2 * (R + 1) / min a 1) ^ 2 * (1 + ∫ w, ‖ρ w‖) * ((1 + ‖y‖) ^ 2)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_bound_kernelSmooth_zero
  refine ⟨C, hC0, fun a ha N x ρ hρ R hR0 hxR hρR y => ?_⟩
  set k : ℝ := (2 * (R + 1) / min a 1) ^ 2 with hk
  have hk0 : 0 ≤ k := sq_nonneg _
  have hK : ∀ w : Space, ‖w‖ ≤ R → ∀ y : Space,
      ‖kernelSmooth φ a (y - w)‖ ≤ C * k * ((1 + ‖y‖) ^ 2)⁻¹ := fun w hw y => by
    refine (hC a ha (y - w)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_sq_max_le_of_norm_le ha hR0 hw y) hC0
  set B : ℝ := C * k * ((1 + ‖y‖) ^ 2)⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : ‖empSmoothField φ a N x y‖ ≤ B := by
    unfold empSmoothField
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (N : ℝ)⁻¹ * ‖∑ j, kernelSmooth φ a (y - x j)‖
        ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, B :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => hK (x j) (hxR j) y)) (by positivity)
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
    · exact mul_le_mul_of_nonneg_left (hK w (hρR w hw) y) (norm_nonneg _)
  unfold cubeSignedD
  calc _ ≤ ‖empSmoothField φ a N x y‖ + ‖∫ w, ρ w • kernelSmooth φ a (y - w)‖ := norm_sub_le _ _
    _ ≤ B + (∫ w, ‖ρ w‖) * B := add_le_add h1 h2
    _ = _ := by rw [hB]; ring

/-- **Uniform support and `L¹` bound of `ρ_s`** on `[0, T]` for the VP solution. -/
theorem integral_norm_spatialDensity_le_unif {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) (T : ℝ) :
    ∃ R m : ℝ, 0 ≤ R ∧ ∀ s ∈ Icc 0 T, (∀ w, spatialDensity f s w ≠ 0 → ‖w‖ ≤ R) ∧
      ∫ w, ‖spatialDensity f s w‖ ≤ m := by
  obtain ⟨R, hR0, hB⟩ := Prescribed.exists_isC1Bounded hf hfs T
  have hA := Glassey.IsC1Bounded.toAnalytic hB
  obtain ⟨Mρ, hMρ⟩ := Glassey.Analytic.density_bound hA
  have hball : Integrable ((closedBall (0 : Space) R).indicator fun _ => max Mρ 0) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top (x := (0 : Space)) (r := R)).ne)
  refine ⟨R, ∫ w, (closedBall (0 : Space) R).indicator (fun _ => max Mρ 0) w, hR0,
    fun s hs => ⟨fun w hw => Glassey.Analytic.density_support hA hs hw, ?_⟩⟩
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hball
    (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : spatialDensity f s w = 0
  · simp only [hw, norm_zero]
    exact indicator_nonneg (fun _ _ => le_max_right _ _) _
  · have hwR : w ∈ closedBall (0 : Space) R := by
      simpa using Glassey.Analytic.density_support hA hs hw
    rw [indicator_of_mem hwR]
    show ‖spatialDensity f s w‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (hMρ s hs w).trans (le_max_left _ _)

/-- **`sup_{s ∈ [0,T]} ‖D_s‖_p < ∞`** (`p ≥ 2`) along positions `X` continuous on `[0, T]`, with
`ρ_s` the density of the VP solution. -/
theorem exists_uniform_bound_eLpNorm_cubeSignedD {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) (T : ℝ) {N : ℕ}
    {X : ℝ → Existence.Cfg N} (hX : ContinuousOn X (Icc 0 T)) {p : ℝ} (hp : 2 ≤ p) :
    ∃ M : ℝ, ∀ s ∈ Icc 0 T,
      eLpNorm (cubeSignedD φ a N (X s) (spatialDensity f s)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal M := by
  obtain ⟨C, hC0, hC⟩ := norm_cubeSignedD_le_explicit hφ
  obtain ⟨Rf, m, hRf0, hρ⟩ := integral_norm_spatialDensity_le_unif hf hfs T
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.1
    (isCompact_Icc.image_of_continuousOn hX).isBounded
  set R : ℝ := max (max Rf Rx) 0
  have hR0 : 0 ≤ R := le_max_right _ _
  set w : Space → ℝ := fun y => ((1 + ‖y‖) ^ 2)⁻¹
  have hw : MemLp w (ENNReal.ofReal p) volume :=
    memLp_of_norm_le_inv_one_add_sq (M := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      (fun y => by
        rw [one_mul, Real.norm_of_nonneg (by positivity)]) hp
  set c : ℝ := C * (2 * (R + 1) / min a 1) ^ 2 * (1 + max m 0)
  refine ⟨c * (eLpNorm w (ENNReal.ofReal p) volume).toReal, fun s hs => ?_⟩
  have hρi := integrable_spatialDensity_of_vp hf hfs hs
  have hxR : ∀ j, ‖X s j‖ ≤ R := fun j =>
    ((norm_le_pi_norm (X s) j).trans (hRx _ (mem_image_of_mem X hs))).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hρR : ∀ y, spatialDensity f s y ≠ 0 → ‖y‖ ≤ R := fun y hy =>
    (((hρ s hs).1 y hy).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hpt : ∀ y, ‖cubeSignedD φ a N (X s) (spatialDensity f s) y‖ ≤ c * ‖w y‖ := fun y => by
    refine (hC a ha N (X s) _ hρi R hR0 hxR hρR y).trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have hk : 0 ≤ C * (2 * (R + 1) / min a 1) ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hk) (by positivity)
    linarith [(hρ s hs).2, le_max_left m 0]
  have hc0 : 0 ≤ c := by positivity
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (continuous_cubeSignedD hφ ha N (X s) hρi).aestronglyMeasurable
    (Filter.Eventually.of_forall hpt) _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_toReal hw.eLpNorm_lt_top.ne]

end TerminalFieldCoulomb.Cube
