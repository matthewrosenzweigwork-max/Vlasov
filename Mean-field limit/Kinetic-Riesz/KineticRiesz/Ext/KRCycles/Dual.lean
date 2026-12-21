module
public import KineticRiesz.LaneG.FailureSmoothKL
public section
noncomputable section

namespace KRCycles
open MeasureTheory InformationTheory Set
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- A quadratic test bound. This form permits averaging the branch relabellings
without selecting versions of their Radon–Nikodym derivatives. -/
@[expose] def Quad (μ ν : Measure α) (B : ℝ≥0∞) : Prop :=
  ∀ g : α → ℝ≥0∞, Measurable g →
    2 * (∫⁻ x, g x ∂μ) ≤ (∫⁻ x, g x ^ 2 ∂ν) + B

theorem Quad.ac {μ ν : Measure α} {B : ℝ≥0∞} (h : Quad μ ν B) (hB : B ≠ ⊤) :
    μ ≪ ν := by
  intro A hA
  obtain ⟨E,hAE,hE,hν⟩ := exists_measurable_superset_of_null hA
  refine measure_mono_null hAE ?_
  have t := h (E.indicator fun _ => ⊤) (measurable_const.indicator hE)
  have e : (fun x => E.indicator (fun _ => (⊤ : ℝ≥0∞)) x ^ 2) =
      E.indicator (fun _ => (⊤ : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [e, lintegral_indicator_const hE, lintegral_indicator_const hE, hν, mul_zero, zero_add] at t
  by_contra hz
  rw [ENNReal.top_mul hz, ENNReal.mul_top two_ne_zero] at t
  exact hB (top_unique t)

theorem Quad.square {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ≥0∞} (h : Quad μ ν B) (hB : B ≠ ⊤) :
    ∫⁻ x, μ.rnDeriv ν x ^ 2 ∂ν ≤ B := by
  let f (n : ℕ) (x : α) := (n : ℝ≥0∞) ⊓ μ.rnDeriv ν x
  have fm (n) : Measurable (f n) := measurable_const.inf (Measure.measurable_rnDeriv μ ν)
  have hn (n) : (∫⁻ x, f n x ^ 2 ∂ν) ≤ B := by
    have hn' : (∫⁻ x, f n x ^ 2 ∂ν) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _ : α, (n : ℝ≥0∞)^2 ∂ν) ?_
        (lintegral_mono fun x => pow_le_pow_left' inf_le_left 2)
      simp
    apply (ENNReal.add_le_add_iff_left hn').mp
    rw [← two_mul]
    refine le_trans (mul_le_mul' le_rfl ?_) (h _ (fm n))
    conv_rhs => rw [← Measure.withDensity_rnDeriv_eq _ _ (h.ac hB),
      lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) (fm n)]
    exact lintegral_mono fun x => by rw [pow_two]; exact mul_le_mul' inf_le_right le_rfl
  have mono : Monotone (fun n x => f n x ^ 2) :=
    fun _ _ hab _ => pow_le_pow_left' (inf_le_inf (Nat.cast_le.mpr hab) le_rfl) 2
  have e : (fun x => μ.rnDeriv ν x ^ 2) = fun x => ⨆ n, f n x ^ 2 := by
    funext x
    rw [← ENNReal.iSup_pow]
    simp [f, ← iSup_inf_eq, ENNReal.iSup_natCast]
  rw [e, lintegral_iSup (fun n => (fm n).pow_const 2) mono]
  exact iSup_le hn

theorem quad_point (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    klFun x ≤ x ^ 2 / a + x * (Real.log a - 2) + 1 := by
  rw [klFun_apply]
  rcases hx.eq_or_lt with rfl|hp
  · simp
  have h := Real.log_le_sub_one_of_pos (div_pos hp ha)
  rw [Real.log_div hp.ne' ha.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, mul_sub, ← mul_div_assoc, ← sq] at hh
  linarith

theorem Quad.kl {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a : ℝ} (ha : 0 < a) (h : Quad μ ν (ENNReal.ofReal a)) :
    klDiv μ ν ≤ ENNReal.ofReal (Real.log a) := by
  have hac := h.ac ENNReal.ofReal_ne_top
  have hs := h.square ENNReal.ofReal_ne_top
  let r := μ.rnDeriv ν
  let u (x) := (r x).toReal
  have mr : Measurable r := Measure.measurable_rnDeriv _ _
  have hr : ∫⁻ x, r x ∂ν = 1 := (Measure.lintegral_rnDeriv hac).trans measure_univ
  have hu : Integrable u ν := integrable_toReal_of_lintegral_ne_top mr.aemeasurable (by simp [hr])
  have hu1 : ∫ x, u x ∂ν = 1 := by
    rw [show u = (fun x => (r x).toReal) from rfl,
      integral_toReal mr.aemeasurable ((Measure.rnDeriv_ne_top μ ν).mono fun _ hx => lt_top_iff_ne_top.mpr hx), hr, ENNReal.toReal_one]
  have hs₂ : (fun x => u x ^ 2) = fun x => (r x ^ 2).toReal := by
    simp [u]
  have hi : Integrable (fun x => u x ^ 2) ν := by
    rw [hs₂]
    exact integrable_toReal_of_lintegral_ne_top (mr.pow_const 2).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs)
  have hu2 : ∫ x, u x ^ 2 ∂ν ≤ a := by
    rw [hs₂, integral_toReal (mr.pow_const 2).aemeasurable (by
      filter_upwards [Measure.rnDeriv_ne_top μ ν] with x hx using lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hx))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans (ENNReal.toReal_ofReal ha.le).le
  have hp x := quad_point (u x) a ENNReal.toReal_nonneg ha
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hp x)) ?_
  have hI : Integrable (fun x => u x ^ 2 / a + u x * (Real.log a - 2) + 1) ν :=
    ((hi.div_const a).add (hu.mul_const (Real.log a - 2))).add (integrable_const 1)
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all ν fun x => (klFun_nonneg (show 0 ≤ u x from ENNReal.toReal_nonneg)).trans (hp x))]
  apply ENNReal.ofReal_le_ofReal
  have hI₁ : Integrable (fun x => u x ^ 2 / a + u x * (Real.log a - 2)) ν :=
    (hi.div_const a).add (hu.mul_const (Real.log a - 2))
  rw [integral_add hI₁ (integrable_const 1),
    integral_add (hi.div_const a) (hu.mul_const _), integral_div, integral_mul_const,
    hu1, integral_const, probReal_univ, one_smul]
  linarith [div_le_one_of_le₀ hu2 ha.le]

end KRCycles
end
