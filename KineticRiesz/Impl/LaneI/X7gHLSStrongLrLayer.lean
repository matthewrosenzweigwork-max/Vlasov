module

public import KineticRiesz.Impl.LaneI.X7gHLSStrongLr
public import KineticRiesz.Impl.LaneI.X7gHLSRpowInt
public import Mathlib.MeasureTheory.Integral.Layercake

set_option autoImplicit false

/-!
# X7g IC.6.5c (part 2): layer cake for `f^r` and the one-level bound

* `integral_rpow_weight`: `∫_0^b r t^(r-1) dt = b^r` for `1 < r`.
* `lintegral_rpow_eq_layer`: real layer cake for `∫⁻ f^r` (Mathlib's `lintegral_comp_eq_lintegral_meas_lt_mul`).
* `level_weight_le`: for an ENNReal level `A`, the `t`-integral of `r t^(r-1) (2/t) 1{t/2 < A} A` over `t > 0`
  is at most `r 2^r/(r-1) A^r`.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gHLS

open MeasureTheory Set
open scoped ENNReal

/-- `∫_0^b r t^(r-1) dt = b^r` for `1 < r`. -/
lemma integral_rpow_weight {r b : ℝ} (hr : 1 < r) :
    ∫ t in (0:ℝ)..b, r * t ^ (r - 1) = b ^ r := by
  have hr0 : r ≠ 0 := (show (0:ℝ) < r by linarith).ne'
  have e : r - 1 + 1 = r := by ring
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  rw [e, Real.zero_rpow hr0, sub_zero]
  field_simp

/-- Real layer cake for `f^r` with a nonnegative measurable `f` on `Pos d`. -/
lemma lintegral_rpow_eq_layer {d : ℕ} {r : ℝ} (hr : 1 < r) {f : KineticRiesz.Pos d → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (f x ^ r)
      = ∫⁻ t in Ioi (0:ℝ), volume {x | t < f x} * ENNReal.ofReal (r * t ^ (r - 1)) := by
  have hint : ∀ t : ℝ, 0 < t → IntervalIntegrable (fun s : ℝ => r * s ^ (r - 1)) volume 0 t :=
    fun t _ => (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1:ℝ) < r - 1)).const_mul r
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ r * t ^ (r - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (Set.mem_Ioi.1 ht).le _)
  have h := lintegral_comp_eq_lintegral_meas_lt_mul (μ := volume) (f := f)
    (g := fun s : ℝ => r * s ^ (r - 1)) (Filter.Eventually.of_forall hf_nn) hf.aemeasurable hint hnn
  have key : ∀ x, ENNReal.ofReal (∫ s in (0:ℝ)..f x, r * s ^ (r - 1)) = ENNReal.ofReal (f x ^ r) := by
    intro x
    rw [integral_rpow_weight hr]
  simp only [key] at h
  exact h

/-- The one-level bound: for `A : ℝ≥0∞`,
`∫_{t>0} r t^(r-1) (ofReal (t/2))⁻¹ 1{ofReal (t/2) < A} A dt ≤ ofReal (r 2^r/(r-1)) A^r`. -/
lemma level_weight_le {r : ℝ} (hr : 1 < r) (A : ℝ≥0∞) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (r * t ^ (r - 1))
        * ((ENNReal.ofReal (t / 2))⁻¹ * (if ENNReal.ofReal (t / 2) < A then A else 0))
      ≤ ENNReal.ofReal (r * 2 ^ r / (r - 1)) * A ^ r := by
  have hr0 : 0 < r := by linarith
  have hr1 : r - 1 ≠ 0 := (show (0:ℝ) < r - 1 by linarith).ne'
  have hK : 0 < r * 2 ^ r / (r - 1) :=
    div_pos (mul_pos hr0 (Real.rpow_pos_of_pos (by norm_num) r)) (by linarith)
  by_cases hA : A = ⊤
  · subst hA
    rw [ENNReal.top_rpow_of_pos hr0, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    exact le_top
  · obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 ≤ a ∧ A = ENNReal.ofReal a :=
      ⟨A.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hA).symm⟩
    rcases ha.eq_or_lt with rfl | ha0
    · simp
    · have hpt : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (r * t ^ (r - 1))
          * ((ENNReal.ofReal (t / 2))⁻¹
              * (if ENNReal.ofReal (t / 2) < ENNReal.ofReal a then ENNReal.ofReal a else 0))
          = (Ioo 0 (2 * a)).indicator
              (fun t => ENNReal.ofReal (2 * r * t ^ (r - 2)) * ENNReal.ofReal a) t := by
        intro t ht
        have ht0 : (0:ℝ) < t := ht
        by_cases hta : t < 2 * a
        · have hlt : ENNReal.ofReal (t / 2) < ENNReal.ofReal a :=
            (ENNReal.ofReal_lt_ofReal_iff ha0).2 (by linarith)
          rw [indicator_of_mem (show t ∈ Ioo 0 (2 * a) from ⟨ht0, hta⟩), if_pos hlt]
          have hnn : (0:ℝ) ≤ r * t ^ (r - 1) := mul_nonneg hr0.le (Real.rpow_nonneg ht0.le _)
          have h2 : ENNReal.ofReal (r * t ^ (r - 1)) * (ENNReal.ofReal (t / 2))⁻¹
              = ENNReal.ofReal (2 * r * t ^ (r - 2)) := by
            rw [← ENNReal.ofReal_inv_of_pos (by linarith : (0:ℝ) < t / 2),
              ← ENNReal.ofReal_mul hnn]
            congr 1
            have e : r - 2 = r - 1 - 1 := by ring
            rw [e, Real.rpow_sub_one ht0.ne' (r - 1), inv_div]
            ring
          rw [← mul_assoc, h2]
        · have hnlt : ¬ ENNReal.ofReal (t / 2) < ENNReal.ofReal a := fun h => hta (by
            have := (ENNReal.ofReal_lt_ofReal_iff ha0).1 h
            linarith)
          rw [indicator_of_notMem (show t ∉ Ioo 0 (2 * a) from fun h => hta h.2), if_neg hnlt,
            mul_zero, mul_zero]
      have hX : 0 ≤ 2 * r * (2 * a) ^ (r - 1) / (r - 1) :=
        div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) (by linarith)
      have hEq : 2 * r * (2 * a) ^ (r - 1) / (r - 1) * a = r * 2 ^ r / (r - 1) * a ^ r := by
        have ha' : a ≠ 0 := ha0.ne'
        rw [Real.mul_rpow (by norm_num) ha0.le, Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0),
          Real.rpow_sub_one ha']
        field_simp
      calc ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (r * t ^ (r - 1))
            * ((ENNReal.ofReal (t / 2))⁻¹
                * (if ENNReal.ofReal (t / 2) < ENNReal.ofReal a then ENNReal.ofReal a else 0))
          = ∫⁻ t in Ioi (0:ℝ), (Ioo 0 (2 * a)).indicator
              (fun t => ENNReal.ofReal (2 * r * t ^ (r - 2)) * ENNReal.ofReal a) t :=
            setLIntegral_congr_fun measurableSet_Ioi hpt
        _ = ∫⁻ t in Ioo 0 (2 * a), ENNReal.ofReal (2 * r * t ^ (r - 2)) * ENNReal.ofReal a := by
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
              Set.inter_eq_left.2 Set.Ioo_subset_Ioi_self]
        _ = (∫⁻ t in Ioo 0 (2 * a), ENNReal.ofReal (2 * r * t ^ (r - 2))) * ENNReal.ofReal a := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal (2 * r * (2 * a) ^ (r - 1) / (r - 1)) * ENNReal.ofReal a := by
            rw [lintegral_Ioo_rpow_eq hr (by linarith : (0:ℝ) < 2 * a) (by linarith : (0:ℝ) ≤ 2 * r)]
        _ ≤ ENNReal.ofReal (r * 2 ^ r / (r - 1)) * (ENNReal.ofReal a) ^ r := by
            rw [ENNReal.ofReal_rpow_of_nonneg ha hr0.le, ← ENNReal.ofReal_mul hX,
              ← ENNReal.ofReal_mul hK.le, hEq]

end KineticRiesz.Impl.LaneI.X7gHLS
