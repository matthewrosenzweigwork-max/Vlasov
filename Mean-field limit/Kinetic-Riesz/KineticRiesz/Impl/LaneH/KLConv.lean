module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# [EXT-klconv] two-point convexity of `klDiv` in its first argument (Lane H helper)
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneH

open InformationTheory

variable {α : Type*} {mα : MeasurableSpace α}

/-- Pointwise convexity of `klFun ∘ toReal` along a two-point mixture of finite values. -/
lemma ofReal_klFun_mix_le (t : ℝ≥0) (ht : t ≤ 1) {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (klFun ((t : ℝ≥0∞) * a + ((1 - t : ℝ≥0) : ℝ≥0∞) * b).toReal) ≤
      (t : ℝ≥0∞) * ENNReal.ofReal (klFun a.toReal) +
        ((1 - t : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (klFun b.toReal) := by
  have hsum : ((t : ℝ≥0∞) * a + ((1 - t : ℝ≥0) : ℝ≥0∞) * b).toReal =
      (t : ℝ) * a.toReal + ((1 - t : ℝ≥0) : ℝ) * b.toReal := by
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ha)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hb), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal]
  have h1t : ((1 - t : ℝ≥0) : ℝ) = 1 - (t : ℝ) := NNReal.coe_sub ht
  have hab : (t : ℝ) + ((1 - t : ℝ≥0) : ℝ) = 1 := by rw [h1t]; ring
  have hconv := convexOn_klFun.2 (mem_Ici.2 (ENNReal.toReal_nonneg (a := a)))
    (mem_Ici.2 (ENNReal.toReal_nonneg (a := b))) (NNReal.coe_nonneg t)
    (NNReal.coe_nonneg (1 - t)) hab
  simp only [smul_eq_mul] at hconv
  rw [hsum]
  calc ENNReal.ofReal (klFun ((t : ℝ) * a.toReal + ((1 - t : ℝ≥0) : ℝ) * b.toReal))
      ≤ ENNReal.ofReal ((t : ℝ) * klFun a.toReal + ((1 - t : ℝ≥0) : ℝ) * klFun b.toReal) :=
        ENNReal.ofReal_le_ofReal hconv
    _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg t) (klFun_nonneg (ENNReal.toReal_nonneg (a := a))))
          (mul_nonneg (NNReal.coe_nonneg (1 - t)) (klFun_nonneg (ENNReal.toReal_nonneg (a := b)))),
          ENNReal.ofReal_mul (NNReal.coe_nonneg t), ENNReal.ofReal_mul (NNReal.coe_nonneg (1 - t)),
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- **[EXT-klconv]** Two-point convexity of the Kullback-Leibler divergence in its first
argument, for finite measures. -/
theorem klDiv_mix_le {μ₁ μ₂ ν : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν] (t : ℝ≥0) (ht : t ≤ 1) :
    klDiv (t • μ₁ + (1 - t) • μ₂) ν ≤
      (t : ℝ≥0∞) * klDiv μ₁ ν + ((1 - t : ℝ≥0) : ℝ≥0∞) * klDiv μ₂ ν := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne t 1 with rfl | ht1
  · simp
  have h1t0 : (1 - t : ℝ≥0) ≠ 0 := (tsub_pos_of_lt (lt_of_le_of_ne ht ht1)).ne'
  by_cases h₁ : μ₁ ≪ ν
  swap
  · rw [klDiv_of_not_ac h₁, ENNReal.mul_top (by exact_mod_cast ht0), top_add]
    exact le_top
  by_cases h₂ : μ₂ ≪ ν
  swap
  · rw [klDiv_of_not_ac h₂, ENNReal.mul_top (by exact_mod_cast h1t0), add_top]
    exact le_top
  have hmix : t • μ₁ + (1 - t) • μ₂ ≪ ν :=
    (Measure.AbsolutelyContinuous.smul_left h₁ _).add_left
      (Measure.AbsolutelyContinuous.smul_left h₂ _)
  rw [klDiv_eq_lintegral_klFun_of_ac hmix, klDiv_eq_lintegral_klFun_of_ac h₁,
    klDiv_eq_lintegral_klFun_of_ac h₂, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [Measure.rnDeriv_add' (t • μ₁) ((1 - t) • μ₂) ν,
    Measure.rnDeriv_smul_left' μ₁ ν t, Measure.rnDeriv_smul_left' μ₂ ν (1 - t),
    Measure.rnDeriv_lt_top μ₁ ν, Measure.rnDeriv_lt_top μ₂ ν] with x hadd hs1 hs2 hf1 hf2
  rw [hadd, Pi.add_apply, hs1, hs2]
  simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact ofReal_klFun_mix_le t ht hf1.ne hf2.ne

end KineticRiesz.Impl.LaneH
