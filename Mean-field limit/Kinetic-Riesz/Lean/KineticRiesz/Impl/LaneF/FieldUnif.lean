module

public import KineticRiesz.Impl.LaneA.FieldSmooth
public import KineticRiesz.Frozen.LaneF.CompField

/-!
# lem:est, LE-11 (part a): bounded and Lipschitz phase-density fields

For a phase density `f` with `|f| ≤ A` supported in `‖z‖ ≤ R`, the field
`x ↦ ∫ K_s(x - y.1) d(densMeas f)(y)` is bounded by `A |B_R| (c_{d,s} + |B_R|)`; if moreover `f` is
`Lg`-Lipschitz it is Lipschitz at scales `≤ 1` with constant `Lg |B_{R+1}| (c_{d,s} + |B_{R+1}|)`.
Hence `compField` is bounded and globally Lipschitz with constants depending only on `A, Lg, R` and the
total weight `∑ |ω_j|`. Only A's `nearOne` bounds are used (`norm_rieszForce_le_nearOne_add_one`,
`lintegral_nearOne`); no derivative falls on the kernel.

This is the "field from densities" layer of the uniform flow bounds; the uniform-in-`N` density bounds
themselves are the closeness part of LE-11.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

public section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneF

open KineticRiesz KineticRiesz.LaneF KineticRiesz.LaneA

variable {d : ℕ}

/-- The constant `|B_R| (c_{d,s} + |B_R|)`. -/
@[expose] noncomputable def fieldConst (d : ℕ) (s R : ℝ) : ℝ :=
  volume.real (closedBall (0 : Pos d) R) * (nearConst d s + volume.real (closedBall (0 : Pos d) R))

theorem fieldConst_nonneg {s : ℝ} (hsd : s + 1 < d) (R : ℝ) : 0 ≤ fieldConst d s R :=
  mul_nonneg measureReal_nonneg (add_nonneg (nearConst_nonneg hsd) measureReal_nonneg)

/-- Lebesgue bound for `∫ |g(y)| |K(x - y.1)| dy` over phase space. -/
theorem lintegral_phase_kernel_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {g : Phase d → ℝ} {A R : ℝ} (hA : ∀ y, |g y| ≤ A) (hR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R) (x : Pos d) :
    ∫⁻ y : Phase d, ENNReal.ofReal (|g y| * ‖rieszForce s (x - y.1)‖) ≤
      ENNReal.ofReal (A * fieldConst d s R) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  set B := closedBall (0 : Pos d) R with hB
  have hpt : ∀ y : Phase d, ENNReal.ofReal (|g y| * ‖rieszForce s (x - y.1)‖) ≤
      (ENNReal.ofReal A * B.indicator (fun y1 => ENNReal.ofReal (nearOne s (x - y1) + 1)) y.1) *
        B.indicator (fun _ => (1 : ℝ≥0∞)) y.2 := by
    intro y
    by_cases hy : g y = 0
    · simp [hy]
    have hyR := hR y hy
    have h1 : y.1 ∈ B := by
      rw [hB, mem_closedBall_zero_iff]; exact (norm_fst_le y).trans hyR
    have h2 : y.2 ∈ B := by
      rw [hB, mem_closedBall_zero_iff]; exact (norm_snd_le y).trans hyR
    rw [indicator_of_mem h1, indicator_of_mem h2, mul_one, ← ENNReal.ofReal_mul hA0]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (hA y) (norm_rieszForce_le_nearOne_add_one hs _)
      (norm_nonneg _) hA0)
  have hm1 : Measurable (fun y1 : Pos d =>
      ENNReal.ofReal A * B.indicator (fun y1 => ENNReal.ofReal (nearOne s (x - y1) + 1)) y1) := by
    refine measurable_const.mul (Measurable.indicator ?_ measurableSet_closedBall)
    exact (((measurable_nearOne s).comp (measurable_const.sub measurable_id)).add
      measurable_const).ennreal_ofReal
  have hm2 : Measurable (fun y2 : Pos d => B.indicator (fun _ => (1 : ℝ≥0∞)) y2) :=
    measurable_const.indicator measurableSet_closedBall
  calc _ ≤ ∫⁻ y : Phase d, (ENNReal.ofReal A *
          B.indicator (fun y1 => ENNReal.ofReal (nearOne s (x - y1) + 1)) y.1) *
          B.indicator (fun _ => (1 : ℝ≥0∞)) y.2 := lintegral_mono hpt
    _ = (∫⁻ y1 : Pos d, ENNReal.ofReal A *
          B.indicator (fun y1 => ENNReal.ofReal (nearOne s (x - y1) + 1)) y1) *
          ∫⁻ y2 : Pos d, B.indicator (fun _ => (1 : ℝ≥0∞)) y2 := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable
    _ ≤ (ENNReal.ofReal A * ENNReal.ofReal (nearConst d s + volume.real B)) *
          ENNReal.ofReal (volume.real B) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        · rw [lintegral_indicator measurableSet_closedBall]
          calc ∫⁻ y1 in B, ENNReal.ofReal (nearOne s (x - y1) + 1)
              ≤ ∫⁻ y1 in B, (ENNReal.ofReal (nearOne s (x - y1)) + 1) := by
                refine lintegral_mono fun y1 => ?_
                rw [ENNReal.ofReal_add (nearOne_nonneg s _) zero_le_one, ENNReal.ofReal_one]
            _ = (∫⁻ y1 in B, ENNReal.ofReal (nearOne s (x - y1))) + volume B := by
                rw [lintegral_add_right _ measurable_const, setLIntegral_const, one_mul]
            _ ≤ (∫⁻ y1, ENNReal.ofReal (nearOne s (x - y1))) + volume B := by
                gcongr; exact Measure.restrict_le_self
            _ = ENNReal.ofReal (nearConst d s + volume.real B) := by
                have hsl := lintegral_sub_left_pos (fun t => ENNReal.ofReal (nearOne s t)) x
                rw [hsl, lintegral_nearOne hd hsd, ENNReal.ofReal_add (nearConst_nonneg hsd)
                  measureReal_nonneg, ofReal_measureReal measure_closedBall_lt_top.ne]
        · rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, one_mul,
            ofReal_measureReal measure_closedBall_lt_top.ne]
    _ = ENNReal.ofReal (A * fieldConst d s R) := by
        rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (by
          have := nearConst_nonneg hsd; positivity), fieldConst, ← hB]
        congr 1; ring

theorem integrable_phase_kernel (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {g : Phase d → ℝ} (hg : Measurable g) {A R : ℝ} (hA : ∀ y, |g y| ≤ A)
    (hR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R) (x : Pos d) :
    Integrable (fun y : Phase d => g y • rieszForce s (x - y.1)) := by
  refine ⟨(hg.smul ((measurable_rieszForce s).comp
    (measurable_const.sub measurable_fst))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := A * fieldConst d s R))
  refine (lintegral_mono fun y => ?_).trans (lintegral_phase_kernel_le hd hs hsd hA hR x)
  rw [norm_smul, Real.norm_eq_abs]

theorem norm_integral_phase_kernel_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {g : Phase d → ℝ} {A R : ℝ} (hA : ∀ y, |g y| ≤ A) (hR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R) (x : Pos d) :
    ‖∫ y : Phase d, g y • rieszForce s (x - y.1)‖ ≤ A * fieldConst d s R := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hA0 (fieldConst_nonneg hsd R)) ?_)
  refine (lintegral_mono fun y => ?_).trans (lintegral_phase_kernel_le hd hs hsd hA hR x)
  rw [norm_smul, Real.norm_eq_abs]

/-- The `densMeas` field as a Lebesgue integral against the positive part. -/
theorem integral_densMeas_kernel {f : Phase d → ℝ} (hf : Measurable f) (s : ℝ) (x : Pos d) :
    ∫ y, rieszForce s (x - y.1) ∂(densMeas f) =
      ∫ y : Phase d, max (f y) 0 • rieszForce s (x - y.1) := by
  unfold densMeas
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']

/-- **Bound** for the field of one phase density. -/
theorem norm_densMeas_field_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {f : Phase d → ℝ} (hf : Measurable f) {A R : ℝ} (hA : ∀ y, |f y| ≤ A)
    (hR : ∀ y, f y ≠ 0 → ‖y‖ ≤ R) (x : Pos d) :
    ‖∫ y, rieszForce s (x - y.1) ∂(densMeas f)‖ ≤ A * fieldConst d s R := by
  rw [integral_densMeas_kernel hf]
  refine norm_integral_phase_kernel_le hd hs hsd (fun y => ?_) (fun y hy => hR y ?_) x
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hA y)) ((abs_nonneg _).trans (hA y))
  · intro h; exact hy (by rw [h, max_self])

/-- **Lipschitz bound at scale `≤ 1`** for the field of one phase density. -/
theorem norm_densMeas_field_sub_le (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d)
    {f : Phase d → ℝ} {Lg : ℝ≥0} (hf : LipschitzWith Lg f) {R : ℝ}
    (hR : ∀ y, f y ≠ 0 → ‖y‖ ≤ R) (x x' : Pos d) (hxx : ‖x - x'‖ ≤ 1) :
    ‖∫ y, rieszForce s (x - y.1) ∂(densMeas f) - ∫ y, rieszForce s (x' - y.1) ∂(densMeas f)‖ ≤
      (Lg * fieldConst d s (R + 1)) * ‖x - x'‖ := by
  have hfm : Measurable f := hf.continuous.measurable
  rw [integral_densMeas_kernel hfm, integral_densMeas_kernel hfm]
  set g : Phase d → ℝ := fun y => max (f y) 0 with hg
  set e : Phase d := (x' - x, 0) with he
  have hgL : LipschitzWith Lg g := hf.max_const 0
  have hgR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R := fun y hy => hR y (fun h => hy (by rw [hg]; simp [h]))
  -- translate the second integral by `e`
  have htr : ∫ y : Phase d, g y • rieszForce s (x' - y.1) =
      ∫ y : Phase d, g (y + e) • rieszForce s (x - y.1) := by
    rw [Measure.volume_eq_prod,
      ← integral_add_right_eq_self (fun y : Phase d => g y • rieszForce s (x' - y.1)) e]
    congr 1; funext y
    simp only [he, Prod.fst_add]
    congr 2; abel
  rw [htr]
  set k : Phase d → ℝ := fun y => g y - g (y + e) with hk
  have hkA : ∀ y, |k y| ≤ Lg * ‖x - x'‖ := by
    intro y
    have := hgL.dist_le_mul y (y + e)
    rw [Real.dist_eq, dist_eq_norm, show y - (y + e) = -e by abel, norm_neg] at this
    have hen : ‖e‖ = ‖x - x'‖ := by
      rw [he, Prod.norm_def, norm_zero, norm_sub_rev]; exact max_eq_left (norm_nonneg _)
    rw [hen] at this; exact this
  have hkR : ∀ y, k y ≠ 0 → ‖y‖ ≤ R + 1 := by
    intro y hy
    have hen : ‖e‖ ≤ 1 := by
      rw [he, Prod.norm_def, norm_zero, norm_sub_rev, max_eq_left (norm_nonneg _)]; exact hxx
    by_cases h1 : g y = 0
    · have h2 : g (y + e) ≠ 0 := fun h2 => hy (by simp [hk, h1, h2])
      have := hgR _ h2
      calc ‖y‖ = ‖(y + e) - e‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖y + e‖ + ‖e‖ := norm_sub_le _ _
        _ ≤ R + 1 := add_le_add this hen
    · linarith [hgR y h1, norm_nonneg y]
  have hgm : Measurable g := hgL.continuous.measurable
  have hgem : Measurable (fun y => g (y + e)) := hgm.comp (measurable_id.add_const e)
  -- integrability of both pieces
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |g y| ≤ M := by
    refine ⟨Lg * (|R| + 1) + |g 0|, fun y => ?_⟩
    by_cases hy : g y = 0
    · rw [hy, abs_zero]; positivity
    · have h1 := hgL.dist_le_mul y 0
      rw [Real.dist_eq, dist_zero_right] at h1
      have h2 := hgR y hy
      have h3 : |g y| ≤ |g y - g 0| + |g 0| := by
        have := abs_sub_abs_le_abs_sub (g y) (g 0); linarith
      have h4 : (Lg : ℝ) * ‖y‖ ≤ Lg * (|R| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self R]) Lg.2
      linarith
  have hi1 := integrable_phase_kernel hd hs hsd hgm hM hgR x
  have hi2 := integrable_phase_kernel hd hs hsd hgem (fun y => hM (y + e))
    (fun y hy => by
      have := hgR _ hy
      have hen : ‖e‖ ≤ 1 := by
        rw [he, Prod.norm_def, norm_zero, norm_sub_rev, max_eq_left (norm_nonneg _)]; exact hxx
      calc ‖y‖ = ‖(y + e) - e‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖y + e‖ + ‖e‖ := norm_sub_le _ _
        _ ≤ R + 1 := add_le_add this hen) x
  rw [← integral_sub hi1 hi2]
  have heq : (fun y : Phase d => g y • rieszForce s (x - y.1) - g (y + e) • rieszForce s (x - y.1)) =
      fun y => k y • rieszForce s (x - y.1) := by
    funext y; rw [hk, sub_smul]
  rw [heq]
  have := norm_integral_phase_kernel_le hd hs hsd hkA hkR x
  calc _ ≤ Lg * ‖x - x'‖ * fieldConst d s (R + 1) := this
    _ = _ := by ring

/-- A function that is `M`-bounded and `L`-Lipschitz at scales `≤ 1` is `max L (2M)`-Lipschitz. -/
theorem lipschitz_of_local {F : Pos d → Pos d} {M L : ℝ} (hM : ∀ x, ‖F x‖ ≤ M)
    (hL : ∀ x x', ‖x - x'‖ ≤ 1 → ‖F x - F x'‖ ≤ L * ‖x - x'‖) :
    LipschitzWith (Real.toNNReal (max L (2 * M))) F := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_of_le_right
    (by linarith [(norm_nonneg _).trans (hM 0)]))]
  by_cases h : ‖x - x'‖ ≤ 1
  · exact (hL x x' h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · push Not at h
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    calc ‖F x - F x'‖ ≤ ‖F x‖ + ‖F x'‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hM x, hM x']
      _ ≤ 2 * M * ‖x - x'‖ := le_mul_of_one_le_right (by positivity) h.le
      _ ≤ max L (2 * M) * ‖x - x'‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- **Uniform field bounds for `compField`**: with phase densities that are `A`-bounded,
`Lg`-Lipschitz and supported in `‖z‖ ≤ R`, the field is bounded by `W A c_R` and globally Lipschitz
with constant `max (W Lg c_{R+1}) (2 W A c_R)`, where `W = ∑ |ω_j|`. -/
theorem compField_bound_lipschitz (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s + 1 < d) {n : ℕ}
    (f₀ : Phase d → ℝ) (ω : Fin n → ℝ) (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (t : ℝ)
    {A R : ℝ} {Lg : ℝ≥0} (hA : ∀ j y, |compDens f₀ Ψ j t y| ≤ A)
    (hL : ∀ j, LipschitzWith Lg (compDens f₀ Ψ j t))
    (hR : ∀ j y, compDens f₀ Ψ j t y ≠ 0 → ‖y‖ ≤ R) :
    (∀ x, ‖compField s f₀ ω Ψ t x‖ ≤ (∑ j, |ω j|) * (A * fieldConst d s R)) ∧
      LipschitzWith (Real.toNNReal (max ((∑ j, |ω j|) * (Lg * fieldConst d s (R + 1)))
        (2 * ((∑ j, |ω j|) * (A * fieldConst d s R))))) (compField s f₀ ω Ψ t) := by
  have hbd : ∀ x, ‖compField s f₀ ω Ψ t x‖ ≤ (∑ j, |ω j|) * (A * fieldConst d s R) := by
    intro x
    unfold compField
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_densMeas_field_le hd hs hsd (hL j).continuous.measurable
      (hA j) (hR j) x) (abs_nonneg _)
  refine ⟨hbd, lipschitz_of_local hbd fun x x' hxx => ?_⟩
  unfold compField
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_densMeas_field_sub_le hd hs hsd (hL j) (hR j) x x' hxx)
    (abs_nonneg _)

end KineticRiesz.Impl.LaneF
