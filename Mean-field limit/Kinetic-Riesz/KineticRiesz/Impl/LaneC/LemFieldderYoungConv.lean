module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import KineticRiesz.Frozen.Shared.Pos

/-!
# lem:fieldder, node ext:young-convolution: Young's convolution inequality (l.2357-2363)

Mathlib has no Young convolution inequality. Here it is in `ℝ≥0∞`-valued `lintegral` form, proved by
the three-factor Hölder inequality (`ENNReal.lintegral_prod_norm_pow_le`) and Tonelli:
for `1 ≤ p, q`, `0 < r`, `1/p + 1/q = 1 + 1/r`,
`∫ (∫ f(y) g(x-y) dy)^r dx ≤ (∫ f^p)^{r/p} (∫ g^q)^{r/q}`.

Consumer: lem:fieldder step A3 (l.2357-2363): `‖d * (1_{|·|≤1}|·|^{-α})‖_{p₂} ≤ C‖d‖_{p₀}‖k‖_{p₁}` with
`1/p₁ = 1 + 1/p₂ - 1/p₀` (exponents from `LemFieldderYoung`).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory
open scoped ENNReal

/-- Pointwise splitting `AB = (A^p B^q)^{1/r} (A^p)^{1/p-1/r} (B^q)^{1/q-1/r}`. -/
theorem young_split {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpr : 1 / r ≤ 1 / p) (hqr : 1 / r ≤ 1 / q) (A B : ℝ≥0∞) :
    (A ^ p * B ^ q) ^ (1 / r) * (A ^ p) ^ (1 / p - 1 / r) * (B ^ q) ^ (1 / q - 1 / r) = A * B := by
  have h1 : (0 : ℝ) ≤ 1 / r := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  have eA : A ^ (p * (1 / r)) * A ^ (p * (1 / p - 1 / r)) = A := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
      (mul_nonneg hp.le (by linarith))]
    have : p * (1 / r) + p * (1 / p - 1 / r) = 1 := by field_simp; ring
    rw [this, ENNReal.rpow_one]
  have eB : B ^ (q * (1 / r)) * B ^ (q * (1 / q - 1 / r)) = B := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
      (mul_nonneg hq.le (by linarith))]
    have : q * (1 / r) + q * (1 / q - 1 / r) = 1 := by field_simp; ring
    rw [this, ENNReal.rpow_one]
  calc A ^ (p * (1 / r)) * B ^ (q * (1 / r)) * A ^ (p * (1 / p - 1 / r)) * B ^ (q * (1 / q - 1 / r))
      = (A ^ (p * (1 / r)) * A ^ (p * (1 / p - 1 / r))) *
          (B ^ (q * (1 / r)) * B ^ (q * (1 / q - 1 / r))) := by ring
    _ = A * B := by rw [eA, eB]

variable {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G}

/-- Pointwise three-factor Hölder step of Young's inequality. -/
theorem young_pointwise [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {p q r : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hpr : 1 / r ≤ 1 / p) (hqr : 1 / r ≤ 1 / q)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (x : G) :
    ∫⁻ y, f y * g (x - y) ∂μ ≤ (∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ) ^ (1 / r) *
      (∫⁻ y, f y ^ p ∂μ) ^ (1 / p - 1 / r) * (∫⁻ y, g y ^ q ∂μ) ^ (1 / q - 1 / r) := by
  have hgx : Measurable fun y => g (x - y) := hg.comp (measurable_const.sub measurable_id)
  let F : Fin 3 → G → ℝ≥0∞ := ![fun y => f y ^ p * g (x - y) ^ q, fun y => f y ^ p,
    fun y => g (x - y) ^ q]
  let P : Fin 3 → ℝ := ![1 / r, 1 / p - 1 / r, 1 / q - 1 / r]
  have hF : ∀ i ∈ (Finset.univ : Finset (Fin 3)), AEMeasurable (F i) μ := by
    intro i _
    fin_cases i
    · exact ((hf.pow_const p).mul (hgx.pow_const q)).aemeasurable
    · exact (hf.pow_const p).aemeasurable
    · exact (hgx.pow_const q).aemeasurable
  have hP : ∑ i ∈ (Finset.univ : Finset (Fin 3)), P i = 1 := by
    simp only [Fin.sum_univ_three, P, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hP0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ P i := by
    intro i _
    fin_cases i
    · show (0 : ℝ) ≤ 1 / r; positivity
    · show (0 : ℝ) ≤ 1 / p - 1 / r; linarith
    · show (0 : ℝ) ≤ 1 / q - 1 / r; linarith
  have key := ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ hF hP hP0
  simp only [Fin.prod_univ_three, F, P, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at key
  have hsub : ∫⁻ y, g (x - y) ^ q ∂μ = ∫⁻ y, g y ^ q ∂μ :=
    lintegral_sub_left_eq_self (fun y => g y ^ q) x
  rw [hsub] at key
  calc ∫⁻ y, f y * g (x - y) ∂μ
      = ∫⁻ y, (f y ^ p * g (x - y) ^ q) ^ (1 / r) * (f y ^ p) ^ (1 / p - 1 / r) *
          (g (x - y) ^ q) ^ (1 / q - 1 / r) ∂μ := by
        congr 1; funext y; rw [young_split hp hq hr hpr hqr]
    _ ≤ _ := key

/-- Young's convolution inequality, `lintegral` form:
`∫ (∫ f(y) g(x-y) dy)^r dx ≤ (∫ f^p)^{r/p} (∫ g^q)^{r/q}` for `1 ≤ p, q`, `0 < r`,
`1/p + 1/q = 1 + 1/r`. -/
theorem young_lintegral [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]
    [μ.IsNegInvariant] {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 0 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ r ∂μ ≤
      (∫⁻ y, f y ^ p ∂μ) ^ (r / p) * (∫⁻ y, g y ^ q ∂μ) ^ (r / q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hiq : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
  have hip : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  have hpr : 1 / r ≤ 1 / p := by linarith
  have hqr : 1 / r ≤ 1 / q := by linarith
  set P := ∫⁻ y, f y ^ p ∂μ with hPdef
  set Q := ∫⁻ y, g y ^ q ∂μ with hQdef
  have hcp : 0 ≤ (1 / p - 1 / r) * r := mul_nonneg (by linarith) hr.le
  have hcq : 0 ≤ (1 / q - 1 / r) * r := mul_nonneg (by linarith) hr.le
  have hHm : Measurable (Function.uncurry fun x y : G => f y ^ p * g (x - y) ^ q) :=
    ((hf.comp measurable_snd).pow_const p).mul
      ((hg.comp (measurable_fst.sub measurable_snd)).pow_const q)
  -- step 1: pointwise
  have step1 : ∀ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ r ≤
      (∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ) * (P ^ ((1 / p - 1 / r) * r) * Q ^ ((1 / q - 1 / r) * r)) := by
    intro x
    have h := ENNReal.rpow_le_rpow (young_pointwise (μ := μ) hp0 hq0 hr hpr hqr hpqr hf hg x) hr.le
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have : 1 / r * r = 1 := by field_simp
    rw [this, ENNReal.rpow_one, mul_assoc]
  -- step 2: Tonelli
  have hmeas : Measurable fun x => ∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ :=
    hHm.lintegral_prod_right'
  have step2 : ∫⁻ x, ∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ ∂μ = P * Q := by
    rw [lintegral_lintegral_swap hHm.aemeasurable]
    have : ∀ y, ∫⁻ x, f y ^ p * g (x - y) ^ q ∂μ = f y ^ p * Q := by
      intro y
      have hm : Measurable fun x => g (x - y) ^ q :=
        (hg.comp (measurable_id.sub measurable_const)).pow_const q
      rw [lintegral_const_mul (f y ^ p) hm]
      congr 1
      exact lintegral_sub_right_eq_self (fun x => g x ^ q) y
    simp_rw [this]
    rw [lintegral_mul_const _ (hf.pow_const p)]
  calc ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ r ∂μ
      ≤ ∫⁻ x, (∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ) *
          (P ^ ((1 / p - 1 / r) * r) * Q ^ ((1 / q - 1 / r) * r)) ∂μ := lintegral_mono step1
    _ = P * Q * (P ^ ((1 / p - 1 / r) * r) * Q ^ ((1 / q - 1 / r) * r)) := by
        rw [lintegral_mul_const _ hmeas, step2]
    _ = (P * P ^ ((1 / p - 1 / r) * r)) * (Q * Q ^ ((1 / q - 1 / r) * r)) := by ring
    _ = P ^ (r / p) * Q ^ (r / q) := by
        congr 1
        · have e := ENNReal.rpow_add_of_nonneg (x := P) 1 ((1 / p - 1 / r) * r) zero_le_one hcp
          rw [ENNReal.rpow_one] at e
          rw [← e]
          congr 1; field_simp; ring
        · have e := ENNReal.rpow_add_of_nonneg (x := Q) 1 ((1 / q - 1 / r) * r) zero_le_one hcq
          rw [ENNReal.rpow_one] at e
          rw [← e]
          congr 1; field_simp; ring

/-- Normed form: `‖f * g‖_r ≤ ‖f‖_p ‖g‖_q` (as `lintegral` powers). -/
theorem young_lintegral_norm [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]
    [μ.IsNegInvariant] {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 0 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ r ∂μ) ^ (1 / r) ≤
      (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) * (∫⁻ y, g y ^ q ∂μ) ^ (1 / q) := by
  have h := ENNReal.rpow_le_rpow (young_lintegral (μ := μ) hp hq hr hpqr hf hg)
    (by positivity : (0 : ℝ) ≤ 1 / r)
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 2 <;> field_simp

variable {d : ℕ}

/-- Lebesgue measure on `Pos d` is invariant under negation (a linear isometry). -/
theorem pos_volume_isNegInvariant : (volume : Measure (Pos d)).IsNegInvariant := by
  refine ⟨?_⟩
  have h := (LinearIsometryEquiv.neg ℝ (E := Pos d)).measurePreserving.map_eq
  simpa [Measure.neg] using h

/-- Young's convolution inequality on `Pos d = ℝ^d` with Lebesgue measure. -/
theorem young_lintegral_pos {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 0 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) {f g : Pos d → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    (∫⁻ x, (∫⁻ y, f y * g (x - y)) ^ r) ^ (1 / r) ≤
      (∫⁻ y, f y ^ p) ^ (1 / p) * (∫⁻ y, g y ^ q) ^ (1 / q) := by
  have := pos_volume_isNegInvariant (d := d)
  exact young_lintegral_norm hp hq hr hpqr hf hg

end KineticRiesz.Impl.LaneC.LemFieldderAux
