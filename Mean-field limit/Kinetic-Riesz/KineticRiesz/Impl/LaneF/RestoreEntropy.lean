module

public import KineticRiesz.Impl.LaneF.RestoreBasic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# lem:restore, nodes R3-R5: the entropy sandwich eq:correctentropy (l.4962-4974)

Abstract form: for probability measures `A ≪ ν`, `B ≤ C ν` and `M = (1-γ) A + γ B`,
`H(M|ν) ≤ (1-γ) H(A|ν) + γ log C` (convexity of `klFun`, R4) and
`(1-γ) H(A|ν) ≤ H(M|ν) + h(γ)` (the two logarithmic lower bounds of l.4966-4972, R5).
Everything is a pointwise inequality between `klFun` of densities, integrated in `ℝ≥0∞`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Real
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneF

open KineticRiesz KineticRiesz.LaneF InformationTheory

/-- `u log u ≤ u log Q` for `0 ≤ u ≤ Q`. -/
theorem restore_mul_log_le {u Q : ℝ} (hu : 0 ≤ u) (huQ : u ≤ Q) :
    u * Real.log u ≤ u * Real.log Q := by
  rcases hu.eq_or_lt with h | h
  · subst h; simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h huQ) hu

/-- Pointwise form of the upper bound (R4). -/
theorem restore_klFun_upper {γ p q C : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hqC : q ≤ C) :
    klFun ((1 - γ) * p + γ * q) ≤ (1 - γ) * klFun p + γ * (q * Real.log C + 1 - q) := by
  have hconv := convexOn_klFun.2 (show p ∈ Ici (0 : ℝ) from hp) (show q ∈ Ici (0 : ℝ) from hq)
    (by linarith : (0 : ℝ) ≤ 1 - γ) hγ0.le (by ring)
  simp only [smul_eq_mul] at hconv
  have hk : klFun q ≤ q * Real.log C + 1 - q := by
    rw [klFun_apply]
    linarith [restore_mul_log_le hq hqC]
  nlinarith

theorem restore_upper_rem_nonneg {γ q C : ℝ} (hγ0 : 0 < γ) (hq : 0 ≤ q) (hqC : q ≤ C) :
    0 ≤ γ * (q * Real.log C + 1 - q) := by
  have h1 := klFun_nonneg hq
  rw [klFun_apply] at h1
  have := restore_mul_log_le hq hqC
  nlinarith

/-- Pointwise form of the lower bound (R5). -/
theorem restore_klFun_lower {γ p q : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (1 - γ) * klFun p ≤ klFun ((1 - γ) * p + γ * q) +
      (-(1 - γ) * Real.log (1 - γ) * p - γ * Real.log γ * q) := by
  set Q := (1 - γ) * p + γ * q with hQdef
  have h1γ : 0 < 1 - γ := by linarith
  have hu : 0 ≤ (1 - γ) * p := mul_nonneg h1γ.le hp
  have hw : 0 ≤ γ * q := mul_nonneg hγ0.le hq
  have hA : (1 - γ) * p * Real.log ((1 - γ) * p) =
      (1 - γ) * p * Real.log (1 - γ) + (1 - γ) * p * Real.log p := by
    rcases hp.eq_or_lt with h | h
    · subst h; simp
    · rw [Real.log_mul h1γ.ne' h.ne']; ring
  have hB : γ * q * Real.log (γ * q) = γ * q * Real.log γ + γ * q * Real.log q := by
    rcases hq.eq_or_lt with h | h
    · subst h; simp
    · rw [Real.log_mul hγ0.ne' h.ne']; ring
  have hQ1 := restore_mul_log_le hu (by linarith : (1 - γ) * p ≤ Q)
  have hQ2 := restore_mul_log_le hw (by linarith : γ * q ≤ Q)
  have hk := klFun_nonneg hq
  rw [klFun_apply] at hk
  rw [klFun_apply, klFun_apply]
  have hQQ : Q * Real.log Q = (1 - γ) * p * Real.log Q + γ * q * Real.log Q := by
    rw [hQdef]; ring
  nlinarith

/-- `∫ (1-γ) ... + γ ...` remainder of the lower bound integrates to `h(γ)`. -/
theorem restore_binEntropy_eq {γ : ℝ} :
    -(1 - γ) * Real.log (1 - γ) - γ * Real.log γ = Real.binEntropy γ := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring

variable {α : Type*} [MeasurableSpace α]

theorem restore_isFinite_mix (A B : Measure α) [IsFiniteMeasure A] [IsFiniteMeasure B]
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : IsFiniteMeasure (a • A + b • B) := by
  constructor
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ha.lt_top (measure_lt_top _ _),
    ENNReal.mul_lt_top hb.lt_top (measure_lt_top _ _)⟩

/-- Density of `a A + b B`. -/
theorem restore_rnDeriv_mix (A B ν : Measure α) [IsFiniteMeasure A] [IsFiniteMeasure B]
    [IsFiniteMeasure ν] {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    ∀ᵐ x ∂ν, ((a • A + b • B).rnDeriv ν x).toReal =
      a.toReal * (A.rnDeriv ν x).toReal + b.toReal * (B.rnDeriv ν x).toReal := by
  have : IsFiniteMeasure (a • A) := by
    constructor; rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ha.lt_top (measure_lt_top _ _)
  have : IsFiniteMeasure (b • B) := by
    constructor; rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hb.lt_top (measure_lt_top _ _)
  filter_upwards [Measure.rnDeriv_add' (a • A) (b • B) ν,
    Measure.rnDeriv_smul_left_of_ne_top' A ν ha, Measure.rnDeriv_smul_left_of_ne_top' B ν hb,
    Measure.rnDeriv_lt_top A ν, Measure.rnDeriv_lt_top B ν] with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ha h4.ne) (ENNReal.mul_ne_top hb h5.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- `B ≤ C ν` bounds the density by `C`. -/
theorem restore_rnDeriv_le_of_le_smul (B ν : Measure α) [IsFiniteMeasure B] [IsFiniteMeasure ν]
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hC : C ≠ ⊤) (hB : B ≤ C • ν) :
    ∀ᵐ x ∂ν, B.rnDeriv ν x ≤ C := by
  have hle : C⁻¹ • B ≤ ν := by
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    calc C⁻¹ * B s ≤ C⁻¹ * (C • ν) s := by gcongr
      _ = ν s := by
        rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hC0 hC, one_mul]
  filter_upwards [Measure.rnDeriv_le_one_of_le hle,
    Measure.rnDeriv_smul_left_of_ne_top' B ν (ENNReal.inv_ne_top.2 hC0)] with x h1 h2
  rw [h2] at h1
  simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply] at h1
  calc B.rnDeriv ν x = C * (C⁻¹ * B.rnDeriv ν x) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hC0 hC, one_mul]
    _ ≤ C * 1 := by gcongr
    _ = C := mul_one C

theorem restore_ac_of_le_smul {B ν : Measure α} {C : ℝ≥0∞} (hB : B ≤ C • ν) : B ≪ ν := by
  intro s hs
  have := hB s
  rw [Measure.smul_apply, hs, smul_zero] at this
  exact nonpos_iff_eq_zero.1 this

/-- R4: `H((1-γ)A + γB | ν) ≤ (1-γ) H(A|ν) + γ log C`. -/
theorem restore_klDiv_mix_upper (A B ν : Measure α) [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] [IsProbabilityMeasure ν] (hA : A ≪ ν) {C : ℝ≥0∞} (hC0 : C ≠ 0)
    (hC : C ≠ ⊤) (hB : B ≤ C • ν) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    klDiv (ENNReal.ofReal (1 - γ) • A + ENNReal.ofReal γ • B) ν ≤
      ENNReal.ofReal (1 - γ) * klDiv A ν + ENNReal.ofReal (γ * Real.log C.toReal) := by
  have hBac := restore_ac_of_le_smul hB
  have hMac : ENNReal.ofReal (1 - γ) • A + ENNReal.ofReal γ • B ≪ ν :=
    (hA.smul_left _).add_left (hBac.smul_left _)
  have := restore_isFinite_mix A B (ENNReal.ofReal_ne_top (r := 1 - γ)) (ENNReal.ofReal_ne_top (r := γ))
  rw [klDiv_eq_lintegral_klFun_of_ac hMac, klDiv_eq_lintegral_klFun_of_ac hA]
  set p : α → ℝ := fun x => (A.rnDeriv ν x).toReal
  set q : α → ℝ := fun x => (B.rnDeriv ν x).toReal
  have hqC : ∀ᵐ x ∂ν, q x ≤ C.toReal := by
    filter_upwards [restore_rnDeriv_le_of_le_smul B ν hC0 hC hB] with x hx
    exact ENNReal.toReal_mono hC hx
  have hpt : ∀ᵐ x ∂ν,
      ENNReal.ofReal (klFun ((ENNReal.ofReal (1 - γ) • A + ENNReal.ofReal γ • B).rnDeriv ν x).toReal)
        ≤ ENNReal.ofReal (1 - γ) * ENNReal.ofReal (klFun (p x)) +
          ENNReal.ofReal (γ * (q x * Real.log C.toReal + 1 - q x)) := by
    filter_upwards [restore_rnDeriv_mix A B ν ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, hqC]
      with x hx hxC
    rw [hx, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hγ0.le,
      ← ENNReal.ofReal_mul (by linarith)]
    refine (ENNReal.ofReal_le_ofReal (restore_klFun_upper hγ0 hγ1 ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg hxC)).trans (ENNReal.ofReal_add_le)
  refine (lintegral_mono_ae hpt).trans ?_
  have hpm : Measurable fun x => ENNReal.ofReal (klFun (p x)) :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp (Measure.measurable_rnDeriv A ν).ennreal_toReal)
  rw [lintegral_add_left (hpm.const_mul _), lintegral_const_mul _ hpm]
  gcongr
  have hq : Integrable q ν := Measure.integrable_toReal_rnDeriv
  have hq1 : ∫ x, q x ∂ν = 1 := by
    rw [Measure.integral_toReal_rnDeriv hBac]; simp
  have hint : Integrable (fun x => γ * (q x * Real.log C.toReal + 1 - q x)) ν :=
    (((hq.mul_const _).add (integrable_const _)).sub hq).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · apply le_of_eq; congr 1
    have h1 : Integrable (fun x => q x * Real.log C.toReal + 1) ν :=
      (hq.mul_const _).add (integrable_const _)
    have e : ∫ x, (q x * Real.log C.toReal + 1 - q x) ∂ν = Real.log C.toReal := by
      rw [integral_sub h1 hq, integral_add (hq.mul_const _) (integrable_const _),
        integral_mul_const, hq1]
      simp
    rw [integral_const_mul, e]
  · filter_upwards [hqC] with x hx
    exact restore_upper_rem_nonneg hγ0 ENNReal.toReal_nonneg hx

/-- R5: `(1-γ) H(A|ν) ≤ H((1-γ)A + γB | ν) + h(γ)`. -/
theorem restore_klDiv_mix_lower (A B ν : Measure α) [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] [IsProbabilityMeasure ν] (hA : A ≪ ν) (hBac : B ≪ ν)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ENNReal.ofReal (1 - γ) * klDiv A ν ≤
      klDiv (ENNReal.ofReal (1 - γ) • A + ENNReal.ofReal γ • B) ν
        + ENNReal.ofReal (Real.binEntropy γ) := by
  have hMac : ENNReal.ofReal (1 - γ) • A + ENNReal.ofReal γ • B ≪ ν :=
    (hA.smul_left _).add_left (hBac.smul_left _)
  have := restore_isFinite_mix A B (ENNReal.ofReal_ne_top (r := 1 - γ)) (ENNReal.ofReal_ne_top (r := γ))
  rw [klDiv_eq_lintegral_klFun_of_ac hMac, klDiv_eq_lintegral_klFun_of_ac hA]
  set p : α → ℝ := fun x => (A.rnDeriv ν x).toReal
  set q : α → ℝ := fun x => (B.rnDeriv ν x).toReal
  have hpm : Measurable fun x => ENNReal.ofReal (klFun (p x)) :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp (Measure.measurable_rnDeriv A ν).ennreal_toReal)
  have hMm : Measurable fun x => ENNReal.ofReal (klFun
      ((ENNReal.ofReal (1 - γ) • A + ENNReal.ofReal γ • B).rnDeriv ν x).toReal) :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp (Measure.measurable_rnDeriv _ ν).ennreal_toReal)
  rw [← lintegral_const_mul _ hpm]
  have hpt : ∀ᵐ x ∂ν, ENNReal.ofReal (1 - γ) * ENNReal.ofReal (klFun (p x)) ≤
      ENNReal.ofReal (klFun ((ENNReal.ofReal (1 - γ) • A + ENNReal.ofReal γ • B).rnDeriv ν x).toReal)
        + ENNReal.ofReal (-(1 - γ) * Real.log (1 - γ) * p x - γ * Real.log γ * q x) := by
    filter_upwards [restore_rnDeriv_mix A B ν ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
      with x hx
    rw [hx, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hγ0.le,
      ← ENNReal.ofReal_mul (by linarith)]
    exact (ENNReal.ofReal_le_ofReal (restore_klFun_lower hγ0 hγ1 ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)).trans ENNReal.ofReal_add_le
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left hMm]
  gcongr
  have hp : Integrable p ν := Measure.integrable_toReal_rnDeriv
  have hq : Integrable q ν := Measure.integrable_toReal_rnDeriv
  have hp1 : ∫ x, p x ∂ν = 1 := by
    rw [Measure.integral_toReal_rnDeriv hA]; simp
  have hq1 : ∫ x, q x ∂ν = 1 := by
    rw [Measure.integral_toReal_rnDeriv hBac]; simp
  have hint : Integrable (fun x => -(1 - γ) * Real.log (1 - γ) * p x - γ * Real.log γ * q x) ν :=
    (hp.const_mul _).sub (hq.const_mul _)
  have hl1 : Real.log (1 - γ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hl2 : Real.log γ ≤ 0 := Real.log_nonpos hγ0.le hγ1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · apply le_of_eq; congr 1
    rw [integral_sub (hp.const_mul _) (hq.const_mul _), integral_const_mul, integral_const_mul,
      hp1, hq1, ← restore_binEntropy_eq]
    ring
  · refine Filter.Eventually.of_forall fun x => ?_
    have h1 : 0 ≤ p x := ENNReal.toReal_nonneg
    have h2 : 0 ≤ q x := ENNReal.toReal_nonneg
    have h3 : 0 ≤ -(1 - γ) * Real.log (1 - γ) * p x :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hl1) h1
    have h4 : 0 ≤ -(γ * Real.log γ * q x) := by
      have : γ * Real.log γ * q x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ0.le hl2) h2
      linarith
    show 0 ≤ -(1 - γ) * Real.log (1 - γ) * p x - γ * Real.log γ * q x
    linarith

end KineticRiesz.Impl.LaneF
