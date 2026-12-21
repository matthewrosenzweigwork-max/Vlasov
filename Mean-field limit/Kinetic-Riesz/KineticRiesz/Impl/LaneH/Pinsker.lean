module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.SubGaussian

/-!
# [EXT-pinsker] Pinsker's inequality for bounded test functions and sets (Lane H helper)

Route: the Gibbs variational inequality (from Mathlib's `integral_llr_tilted_right` and the
nonnegativity of the divergence against the tilted measure) combined with Hoeffding's lemma
(`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`), optimized over the tilt parameter.
-/

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneH

open InformationTheory

variable {α : Type*} {mα : MeasurableSpace α}

/-- Gibbs variational inequality: `∫ f dμ ≤ ∫ llr μ ν dμ + log ∫ exp f dν`. -/
lemma integral_le_integral_llr_add_log {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμν : μ ≪ ν) (h_int : Integrable (llr μ ν) μ) {f : α → ℝ}
    (hfμ : Integrable f μ) (hfν : Integrable (fun x ↦ exp (f x)) ν) :
    ∫ x, f x ∂μ ≤ ∫ x, llr μ ν x ∂μ + log (∫ x, exp (f x) ∂ν) := by
  have : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hfν
  have hac : μ ≪ ν.tilted f := hμν.trans (absolutelyContinuous_tilted hfν)
  have hnn := integral_llr_add_sub_measure_univ_nonneg hac
    (integrable_llr_tilted_right hμν hfμ h_int hfν)
  rw [integral_llr_tilted_right hμν hfμ hfν h_int] at hnn
  simp only [probReal_univ] at hnn
  linarith

/-- If `λΔ ≤ K + λ²c` for every real `λ`, with `0 ≤ c`, then `Δ² ≤ 4cK`. -/
lemma sq_le_of_forall_mul_le {Δ K c : ℝ} (hc : 0 ≤ c) (h : ∀ l : ℝ, l * Δ ≤ K + l ^ 2 * c) :
    Δ ^ 2 ≤ 4 * c * K := by
  rcases hc.lt_or_eq with hc | hc
  · have h1 := h (Δ / (2 * c))
    have h2 : Δ / (2 * c) * Δ = 2 * (Δ ^ 2 / (4 * c)) := by field_simp; ring
    have h3 : (Δ / (2 * c)) ^ 2 * c = Δ ^ 2 / (4 * c) := by field_simp; ring
    rw [h2, h3] at h1
    have h4 : Δ ^ 2 / (4 * c) ≤ K := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at h4
  · subst hc
    have hK : 0 ≤ K := by simpa using h 0
    by_contra hne
    have hΔ : Δ ≠ 0 := by rintro rfl; simp at hne
    have := h ((K + 1) / Δ)
    rw [div_mul_cancel₀ _ hΔ] at this
    linarith

/-- **[EXT-pinsker]**, real form: for probability measures with `klDiv μ ν < ∞` and a measurable
`φ` with values in `[a, b]`, `(∫ φ dμ - ∫ φ dν)² ≤ (b - a)²/2 · KL(μ‖ν)`. -/
theorem sq_integral_sub_le_klDiv_toReal {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hKL : klDiv μ ν ≠ ∞) {φ : α → ℝ} (hφ : Measurable φ) {a b : ℝ}
    (hab : ∀ x, φ x ∈ Icc a b) :
    (∫ x, φ x ∂μ - ∫ x, φ x ∂ν) ^ 2 ≤ (b - a) ^ 2 / 2 * (klDiv μ ν).toReal := by
  obtain ⟨hμν, h_int⟩ := klDiv_ne_top_iff.1 hKL
  rw [toReal_klDiv_of_measure_eq hμν (by simp)]
  set K := ∫ x, llr μ ν x ∂μ
  set m := ∫ x, φ x ∂ν
  have hsg := hasSubgaussianMGF_of_mem_Icc (X := φ) hφ.aemeasurable (ae_of_all ν hab)
  have hc : (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (b - a) ^ 2 / 4 := by
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs]
    rw [div_pow, sq_abs]; norm_num
  have key : ∀ l : ℝ, l * (∫ x, φ x ∂μ - m) ≤ K + l ^ 2 * ((b - a) ^ 2 / 8) := by
    intro l
    have hint : Integrable (fun x ↦ exp (l * φ x)) ν :=
      integrable_exp_mul_of_mem_Icc hφ.aemeasurable (ae_of_all ν hab)
    have hgibbs := integral_le_integral_llr_add_log hμν h_int (f := fun x ↦ l * φ x)
      ((Integrable.of_mem_Icc a b hφ.aemeasurable (ae_of_all μ hab)).const_mul l) hint
    have hmgf := hsg.mgf_le l
    rw [hc] at hmgf
    have hmgf' : ∫ x, exp (l * φ x) ∂ν ≤ exp (l * m) * exp ((b - a) ^ 2 / 4 * l ^ 2 / 2) := by
      have heq : mgf (fun x ↦ φ x - m) ν l = exp (-(l * m)) * ∫ x, exp (l * φ x) ∂ν := by
        rw [mgf, ← integral_const_mul]
        congr 1; ext x
        rw [← exp_add]; ring_nf
      rw [heq] at hmgf
      have := mul_le_mul_of_nonneg_left hmgf (exp_pos (l * m)).le
      rwa [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at this
    have hpos : 0 < ∫ x, exp (l * φ x) ∂ν := integral_exp_pos hint
    have hlog : log (∫ x, exp (l * φ x) ∂ν) ≤ l * m + (b - a) ^ 2 / 4 * l ^ 2 / 2 := by
      have := log_le_log hpos hmgf'
      rwa [log_mul (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp] at this
    rw [integral_const_mul] at hgibbs
    nlinarith
  have := sq_le_of_forall_mul_le (by positivity) key
  linarith

/-- **[EXT-pinsker]**, premise-free `ℝ≥0∞` form:
`(∫ φ dμ - ∫ φ dν)² ≤ (b - a)²/2 · KL(μ‖ν)` for measurable `φ` with values in `[a, b]`. -/
theorem sq_integral_sub_le_klDiv {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {φ : α → ℝ} (hφ : Measurable φ) {a b : ℝ}
    (hab : ∀ x, φ x ∈ Icc a b) :
    ENNReal.ofReal ((∫ x, φ x ∂μ - ∫ x, φ x ∂ν) ^ 2) ≤
      ENNReal.ofReal ((b - a) ^ 2 / 2) * klDiv μ ν := by
  by_cases hKL : klDiv μ ν = ∞
  · rcases eq_or_ne a b with rfl | hne
    · have hconst : ∀ x, φ x = a := fun x ↦ le_antisymm (hab x).2 (hab x).1
      simp [hconst]
    · rw [hKL, ENNReal.mul_top]
      · exact le_top
      · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        have : b - a ≠ 0 := sub_ne_zero.2 hne.symm
        positivity
  · rw [← ENNReal.ofReal_toReal hKL, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sq_integral_sub_le_klDiv_toReal hKL hφ hab)

/-- **[EXT-pinsker]**, set form: `(μ A - ν A)² ≤ KL(μ‖ν)/2`. -/
theorem sq_measureReal_sub_le_klDiv {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) :
    ENNReal.ofReal ((μ.real A - ν.real A) ^ 2) ≤ ENNReal.ofReal (1 / 2) * klDiv μ ν := by
  have h := sq_integral_sub_le_klDiv (μ := μ) (ν := ν) (φ := A.indicator 1)
    (measurable_one.indicator hA) (a := 0) (b := 1) (fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx])
  simp only [integral_indicator_one hA] at h
  norm_num at h ⊢
  exact h

end KineticRiesz.Impl.LaneH
