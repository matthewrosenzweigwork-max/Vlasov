module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import KineticRiesz.Frozen.LaneC.Sec2.DeltaL

/-!
# lem:fieldder, node eq:fieldlp (l.2287-2304): generic tools

* `lintegral_rpow_le_mass_mul`: `(∫⁻ g)^p ≤ μ(univ)^{p-1} ∫⁻ g^p` for `1 ≤ p` (Hölder against `1`);
  used in place of Minkowski in `w` ("Minkowski in `w` gives eq:fieldlp", l.2304) on the window
  `(t₀, t]` of length `≤ H`.
* `lintegral_Lp_finset_sum_le`: Minkowski for finite sums (the sums over scales in eq:g).
* `lintegral_ofReal_mul_rpow_le`: the `L^p` norm of `c F`, `0 ≤ F ≤ 1`, from the `L¹` norm of `F`.
* `band_scale_le`: `L^{D-α} δ_L^{D-1} ≤ H L^{D-α-1}` for `D ≥ 2`, using `δ_L ≤ 1` and, for `L > H`,
  `δ_L ≤ H` "since `N^{-1+δ} H^{-α} ≤ 1`" (l.2302-2303).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory KineticRiesz.LaneC.Sec2
open scoped ENNReal

/-- Jensen on a finite window via Hölder against the constant `1`. -/
theorem lintegral_rpow_le_mass_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ a, g a ∂μ) ^ p ≤ μ Set.univ ^ (p - 1) * ∫⁻ a, g a ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  have hpq := Real.HolderConjugate.conjExponent hp1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hg (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have hp0 : (0 : ℝ) ≤ p := by linarith
  calc (∫⁻ a, g a ∂μ) ^ p
      ≤ ((∫⁻ a, g a ^ p ∂μ) ^ (1 / p) * μ Set.univ ^ (1 / p.conjExponent)) ^ p :=
        ENNReal.rpow_le_rpow h hp0
    _ = (∫⁻ a, g a ^ p ∂μ) * μ Set.univ ^ (p - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        have e1 : 1 / p * p = 1 := one_div_mul_cancel (by linarith)
        have e2 : 1 / p.conjExponent * p = p - 1 := by
          rw [Real.conjExponent]
          have : p - 1 ≠ 0 := by linarith
          field_simp
        rw [e1, e2, ENNReal.rpow_one]
    _ = _ := mul_comm _ _

/-- Minkowski for finite sums of `ℝ≥0∞`-valued functions. -/
theorem lintegral_Lp_finset_sum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {p : ℝ}
    (hp : 1 ≤ p) :
    (∫⁻ a, (∑ i ∈ s, f i a) ^ p ∂μ) ^ (1 / p) ≤ ∑ i ∈ s, (∫⁻ a, f i a ^ p ∂μ) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hp0, lintegral_zero]
    exact (ENNReal.zero_rpow_of_pos (by positivity)).le
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, AEMeasurable (f j) μ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : AEMeasurable (fun a => ∑ j ∈ s, f j a) μ := by
      have h := Finset.aemeasurable_sum s hs
      convert h using 1
      ext a; simp [Finset.sum_apply]
    calc (∫⁻ a, (∑ j ∈ insert i s, f j a) ^ p ∂μ) ^ (1 / p)
        = (∫⁻ a, (f i + fun a => ∑ j ∈ s, f j a) a ^ p ∂μ) ^ (1 / p) := by
          simp only [Finset.sum_insert hi, Pi.add_apply]
      _ ≤ (∫⁻ a, f i a ^ p ∂μ) ^ (1 / p) + (∫⁻ a, (∑ j ∈ s, f j a) ^ p ∂μ) ^ (1 / p) :=
          ENNReal.lintegral_Lp_add_le hfi hsum hp
      _ ≤ (∫⁻ a, f i a ^ p ∂μ) ^ (1 / p) + ∑ j ∈ s, (∫⁻ a, f j a ^ p ∂μ) ^ (1 / p) :=
          add_le_add le_rfl (ih hs)
      _ = _ := (Finset.sum_insert hi (f := fun j => (∫⁻ a, f j a ^ p ∂μ) ^ (1 / p))).symm

/-- `‖c F‖_{L^p} ≤ c ‖F‖_{L^1}^{1/p}` for `0 ≤ F ≤ 1`, `1 ≤ p`. -/
theorem lintegral_ofReal_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} (hF0 : ∀ a, 0 ≤ F a) (hF1 : ∀ a, F a ≤ 1) {c V p : ℝ} (hc : 0 ≤ c)
    (hV : 0 ≤ V) (hp : 1 ≤ p) (hint : ∫⁻ a, ENNReal.ofReal (F a) ∂μ ≤ ENNReal.ofReal V) :
    (∫⁻ a, ENNReal.ofReal (c * F a) ^ p ∂μ) ^ (1 / p) ≤ ENNReal.ofReal (c * V ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hcp : 0 ≤ c ^ p := Real.rpow_nonneg hc _
  have hpt : ∀ a, ENNReal.ofReal (c * F a) ^ p ≤
      ENNReal.ofReal (c ^ p) * ENNReal.ofReal (F a) := by
    intro a
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc (hF0 a)) hp0.le, Real.mul_rpow hc (hF0 a),
      ← ENNReal.ofReal_mul hcp]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hcp)
    simpa using Real.rpow_le_rpow_of_exponent_ge' (hF0 a) (hF1 a) zero_le_one hp
  have h1 : ∫⁻ a, ENNReal.ofReal (c * F a) ^ p ∂μ ≤ ENNReal.ofReal (c ^ p * V) := by
    calc ∫⁻ a, ENNReal.ofReal (c * F a) ^ p ∂μ
        ≤ ∫⁻ a, ENNReal.ofReal (c ^ p) * ENNReal.ofReal (F a) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (c ^ p) * ∫⁻ a, ENNReal.ofReal (F a) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (c ^ p) * ENNReal.ofReal V := mul_le_mul' le_rfl hint
      _ = _ := (ENNReal.ofReal_mul hcp).symm
  calc (∫⁻ a, ENNReal.ofReal (c * F a) ^ p ∂μ) ^ (1 / p)
      ≤ ENNReal.ofReal (c ^ p * V) ^ (1 / p) := ENNReal.rpow_le_rpow h1 (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.mul_rpow hcp hV, ← Real.rpow_mul hc, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- The velocity-band scale term of eq:fieldlp (l.2297-2303): `L^{D-α} δ_L^{D-1} ≤ H L^{D-α-1}`. -/
theorem band_scale_le {N δ H α L D : ℝ} (hN : 0 < N) (hH : 0 < H) (hα : 0 < α) (hL : 0 < L)
    (hL1 : L ≤ 1) (hNH : N ^ (-1 + δ) * H ^ (-α) ≤ 1) (hδ1 : deltaL N δ H α L ≤ 1)
    (hD : 2 ≤ D) :
    L ^ (D - α) * deltaL N δ H α L ^ (D - 1) ≤ H * L ^ (D - α - 1) := by
  have hδ0 : 0 < deltaL N δ H α L := by
    unfold deltaL; have := Real.rpow_pos_of_pos hN (-1 + δ); have := Real.rpow_pos_of_pos hL (-α)
    positivity
  have hLq : 0 ≤ L ^ (D - α - 1) := Real.rpow_nonneg hL.le _
  have hsplit : L ^ (D - α) = L ^ (D - α - 1) * L := by
    rw [← Real.rpow_add_one hL.ne']; ring_nf
  rcases le_or_gt L H with hLH | hHL
  · have h1 : deltaL N δ H α L ^ (D - 1) ≤ 1 :=
      Real.rpow_le_one hδ0.le hδ1 (by linarith)
    calc L ^ (D - α) * deltaL N δ H α L ^ (D - 1) ≤ L ^ (D - α) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL.le _)
      _ = L ^ (D - α - 1) * L := by rw [mul_one, hsplit]
      _ ≤ L ^ (D - α - 1) * H := mul_le_mul_of_nonneg_left hLH hLq
      _ = _ := mul_comm _ _
  · have hLa : L ^ (-α) ≤ H ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hH hHL.le (by linarith)
    have hδH : deltaL N δ H α L ≤ H := by
      unfold deltaL
      have hNp := Real.rpow_pos_of_pos hN (-1 + δ)
      calc N ^ (-1 + δ) * H * L ^ (-α) ≤ N ^ (-1 + δ) * H * H ^ (-α) :=
            mul_le_mul_of_nonneg_left hLa (by positivity)
        _ = H * (N ^ (-1 + δ) * H ^ (-α)) := by ring
        _ ≤ H * 1 := mul_le_mul_of_nonneg_left hNH hH.le
        _ = H := mul_one H
    have h1 : deltaL N δ H α L ^ (D - 1) ≤ H := by
      calc deltaL N δ H α L ^ (D - 1) ≤ deltaL N δ H α L ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith)
        _ = deltaL N δ H α L := Real.rpow_one _
        _ ≤ H := hδH
    have h2 : L ^ (D - α) ≤ L ^ (D - α - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hL hL1 (by linarith)
    calc L ^ (D - α) * deltaL N δ H α L ^ (D - 1) ≤ L ^ (D - α - 1) * H :=
          mul_le_mul h2 h1 (Real.rpow_nonneg hδ0.le _) hLq
      _ = _ := mul_comm _ _

end KineticRiesz.Impl.LaneC.LemFieldderAux
