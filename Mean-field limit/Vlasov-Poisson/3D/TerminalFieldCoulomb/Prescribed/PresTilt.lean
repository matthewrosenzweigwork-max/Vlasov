import Mathlib
import TerminalFieldCoulomb.Frozen.Space

/-!
# The exponential Taylor/Jensen step of `pres_normalizer` (the corresponding source passage)

For a probability density `η` and a bounded `g` with `∫ η g² ≤ S`, `m = ∫ η g` and `|d| M_g ≤ c`:
`1 ≤ ∫ η e^{d (g - m)} ≤ 1 + (e^{2c} + 2c + 1) d² S`, and hence
`|log ∫ η e^{d g} - d m| ≤ (e^{2c} + 2c + 1) d² S`.
-/

namespace TerminalFieldCoulomb.Prescribed

open MeasureTheory
open TerminalFieldCoulomb

/-- Taylor's inequality for the exponential on a bounded interval. -/
theorem exp_le_one_add_add_sq {u M : ℝ} (hu : |u| ≤ M) :
    Real.exp u ≤ 1 + u + (Real.exp M + M + 1) * u ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  by_cases h1 : |u| ≤ 1
  · have := Real.abs_exp_sub_one_sub_id_le h1
    have h2 := (abs_le.1 this).2
    have h3 : 0 ≤ (Real.exp M + M) * u ^ 2 := by
      have := Real.exp_pos M; positivity
    nlinarith
  · rw [not_le] at h1
    have hu2 : 1 ≤ u ^ 2 := by
      have : 1 ≤ |u| ^ 2 := by nlinarith
      rwa [sq_abs] at this
    have hex : Real.exp u ≤ Real.exp M := Real.exp_le_exp.2 ((le_abs_self u).trans hu)
    rcases le_or_gt 0 u with hp | hn
    · have : Real.exp M ≤ Real.exp M * u ^ 2 := by
        have := Real.exp_pos M; nlinarith
      nlinarith [Real.exp_pos M]
    · have hex1 : Real.exp u ≤ 1 := by
        rw [Real.exp_le_one_iff]; exact hn.le
      have habs : -u ≤ M := by rw [abs_of_neg hn] at hu; exact hu
      have : 1 + M ≤ (1 + M) * u ^ 2 := by nlinarith
      nlinarith [Real.exp_pos M]

/-- Taylor/Jensen for a probability density. -/
theorem tilt_bounds {η : Space → ℝ} (hη0 : ∀ y, 0 ≤ η y) (hηi : Integrable η)
    (hη1 : ∫ y, η y = 1) {g : Space → ℝ} (hgc : Continuous g) {Mg : ℝ}
    (hg : ∀ y, |g y| ≤ Mg) {S : ℝ} (hS : ∫ y, η y * g y ^ 2 ≤ S) {d c : ℝ}
    (hd : |d| * Mg ≤ c) :
    let m := ∫ y, η y * g y
    1 ≤ ∫ y, η y * Real.exp (d * (g y - m)) ∧
      ∫ y, η y * Real.exp (d * (g y - m)) ≤ 1 + (Real.exp (2 * c) + 2 * c + 1) * (d ^ 2 * S) := by
  intro m
  have hMg : 0 ≤ Mg := (abs_nonneg _).trans (hg 0)
  have hc0 : 0 ≤ c := (mul_nonneg (abs_nonneg d) hMg).trans hd
  have hgm : Measurable g := hgc.measurable
  have hηm : AEStronglyMeasurable η := hηi.aestronglyMeasurable
  -- integrability
  have hib : ∀ k : Space → ℝ, Measurable k → ∀ K : ℝ, (∀ y, |k y| ≤ K) → Integrable (fun y => η y * k y) := by
    intro k hk K hK
    refine Integrable.mono' (hηi.mul_const K) (hηm.mul hk.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hη0 y)]
    exact mul_le_mul_of_nonneg_left (hK y) (hη0 y)
  have hmabs : |m| ≤ Mg := by
    have h1 : |m| ≤ ∫ y, η y * Mg := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hηi.mul_const Mg) (Filter.Eventually.of_forall fun y => ?_)).trans_eq ?_
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hη0 y)]
        exact mul_le_mul_of_nonneg_left (hg y) (hη0 y)
      · rfl
    rwa [integral_mul_const, hη1, one_mul] at h1
  set u : Space → ℝ := fun y => d * (g y - m) with hu
  have hubd : ∀ y, |u y| ≤ 2 * c := fun y => by
    simp only [hu]
    rw [abs_mul]
    have : |g y - m| ≤ 2 * Mg := (abs_sub _ _).trans (by linarith [hg y])
    calc |d| * |g y - m| ≤ |d| * (2 * Mg) := mul_le_mul_of_nonneg_left this (abs_nonneg d)
      _ = 2 * (|d| * Mg) := by ring
      _ ≤ 2 * c := by linarith
  have hum : Measurable u := by simp only [hu]; fun_prop
  have hint_u : Integrable (fun y => η y * u y) := hib u hum (2 * c) hubd
  have hint_u0 : ∫ y, η y * u y = 0 := by
    simp only [hu]
    have e : ∀ y, η y * (d * (g y - m)) = d * (η y * g y) - d * m * η y := fun y => by ring
    simp_rw [e]
    rw [integral_sub ((hib g hgm Mg hg).const_mul d) (hηi.const_mul (d * m)),
      integral_const_mul, integral_const_mul, hη1]
    simp only [m]; ring
  have hexpb : ∀ y, |Real.exp (u y)| ≤ Real.exp (2 * c) := fun y => by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (hubd y))
  have hint_e : Integrable (fun y => η y * Real.exp (u y)) :=
    hib (fun y => Real.exp (u y)) (Real.measurable_exp.comp hum) _ hexpb
  -- second moment
  have hint_u2 : Integrable (fun y => η y * u y ^ 2) :=
    hib (fun y => u y ^ 2) (hum.pow_const 2) ((2 * c) ^ 2) (fun y => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := hubd y
      have h0 := abs_nonneg (u y)
      calc u y ^ 2 = |u y| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * c) ^ 2 := pow_le_pow_left₀ h0 this 2)
  have hint_g2 : Integrable (fun y => η y * g y ^ 2) :=
    hib (fun y => g y ^ 2) (hgm.pow_const 2) (Mg ^ 2) (fun y => by
      rw [abs_of_nonneg (sq_nonneg _)]
      calc g y ^ 2 = |g y| ^ 2 := (sq_abs _).symm
        _ ≤ Mg ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hg y) 2)
  have hvar : ∫ y, η y * u y ^ 2 ≤ d ^ 2 * S := by
    have e : ∀ y, η y * u y ^ 2 = d ^ 2 * (η y * g y ^ 2) - 2 * d ^ 2 * m * (η y * g y) +
        d ^ 2 * m ^ 2 * η y := fun y => by simp only [hu]; ring
    simp_rw [e]
    have ig : Integrable (fun y => η y * g y) := hib g hgm Mg hg
    have i1 : Integrable (fun y => d ^ 2 * (η y * g y ^ 2)) := hint_g2.const_mul _
    have i2 : Integrable (fun y => 2 * d ^ 2 * m * (η y * g y)) := ig.const_mul _
    have i3 : Integrable (fun y => d ^ 2 * m ^ 2 * η y) := hηi.const_mul _
    have i12 : Integrable (fun y => d ^ 2 * (η y * g y ^ 2) - 2 * d ^ 2 * m * (η y * g y)) :=
      i1.sub i2
    rw [integral_add i12 i3, integral_sub i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, hη1]
    have : m = ∫ y, η y * g y := rfl
    rw [← this]
    nlinarith [sq_nonneg (d * m), mul_le_mul_of_nonneg_left hS (sq_nonneg d)]
  constructor
  · -- lower bound: `e^u ≥ 1 + u`
    have h1 : ∫ y, η y * (1 + u y) ≤ ∫ y, η y * Real.exp (u y) :=
      integral_mono (by
        have : Integrable (fun y => η y + η y * u y) := hηi.add hint_u
        simpa [mul_add] using this) hint_e fun y =>
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u y)]) (hη0 y)
    have h2 : ∫ y, η y * (1 + u y) = 1 := by
      simp_rw [mul_add, mul_one]
      rw [integral_add hηi hint_u, hη1, hint_u0, add_zero]
    linarith
  · have i1 : Integrable (fun y => η y + η y * u y) := hηi.add hint_u
    have i2 : Integrable (fun y => (Real.exp (2 * c) + 2 * c + 1) * (η y * u y ^ 2)) :=
      hint_u2.const_mul _
    have h1 : ∫ y, η y * Real.exp (u y) ≤
        ∫ y, (η y + η y * u y + (Real.exp (2 * c) + 2 * c + 1) * (η y * u y ^ 2)) :=
      integral_mono hint_e (i1.add i2) fun y => by
        have := exp_le_one_add_add_sq (hubd y)
        have := mul_le_mul_of_nonneg_left this (hη0 y)
        nlinarith
    have h2 : ∫ y, (η y + η y * u y + (Real.exp (2 * c) + 2 * c + 1) * (η y * u y ^ 2)) =
        1 + (Real.exp (2 * c) + 2 * c + 1) * ∫ y, η y * u y ^ 2 := by
      rw [integral_add i1 i2, integral_add hηi hint_u, hη1,
        hint_u0, integral_const_mul]; ring
    have h3 : 0 ≤ Real.exp (2 * c) + 2 * c + 1 := by have := Real.exp_pos (2 * c); linarith
    nlinarith [mul_le_mul_of_nonneg_left hvar h3]

/-- The logarithmic form: `|log ∫ η e^{d g} - d m| ≤ (e^{2c} + 2c + 1) d² S`. -/
theorem abs_log_tilt_sub_le {η : Space → ℝ} (hη0 : ∀ y, 0 ≤ η y) (hηi : Integrable η)
    (hη1 : ∫ y, η y = 1) {g : Space → ℝ} (hgc : Continuous g) {Mg : ℝ}
    (hg : ∀ y, |g y| ≤ Mg) {S : ℝ} (hS : ∫ y, η y * g y ^ 2 ≤ S) {d c : ℝ}
    (hd : |d| * Mg ≤ c) :
    |Real.log (∫ y, η y * Real.exp (d * g y)) - d * ∫ y, η y * g y| ≤
      (Real.exp (2 * c) + 2 * c + 1) * (d ^ 2 * S) := by
  obtain ⟨hl, hu⟩ := tilt_bounds hη0 hηi hη1 hgc hg hS hd
  set m := ∫ y, η y * g y with hm
  set Q := ∫ y, η y * Real.exp (d * (g y - m)) with hQ
  have hQpos : 0 < Q := by linarith
  have hZ : ∫ y, η y * Real.exp (d * g y) = Real.exp (d * m) * Q := by
    rw [hQ, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [show d * g y = d * m + d * (g y - m) by ring, Real.exp_add]; ring
  rw [hZ, Real.log_mul (Real.exp_pos _).ne' hQpos.ne', Real.log_exp, add_sub_cancel_left,
    abs_of_nonneg (Real.log_nonneg hl)]
  exact (Real.log_le_sub_one_of_pos hQpos).trans (by linarith)

end TerminalFieldCoulomb.Prescribed
