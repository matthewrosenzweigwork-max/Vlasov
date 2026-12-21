module
public import KineticRiesz.Ext.ICSerre.Slope

/-! The determinant powers in the finite sum over ellipsoids. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.IC
variable {d : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]

/-- With n = d + 1, the d-th power of the density is exactly D². -/
theorem ic_weight_root (hd : 1 ≤ d) {r D f B : ℝ}
    (hr : 0 < r) (hf : 0 < f) (hB : 0 < B) (he : f^d = D^2) :
    (D * (D * r^(d+1) * f / B)) ^ (1 / ((d:ℝ)+1)) =
      r * f / B ^ (1 / ((d:ℝ)+1)) := by
  have h : D * (D * r^(d+1) * f / B) = (r * f)^(d+1) / B := by
    rw [mul_pow, pow_succ f, he]
    ring
  rw [h,Real.div_rpow (by positivity) hB.le,
    ← Real.rpow_natCast_mul (mul_pos hr hf).le,Nat.cast_add,Nat.cast_one,
    mul_one_div_cancel (by positivity : (d:ℝ)+1 ≠ 0),Real.rpow_one]

theorem ic_cell_bound (hd : 1 ≤ d) {r D f B H V L ε : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D) (hf : 0 < f) (hB : 0 < B) (hH : 0 ≤ H)
    (he : f^d = D^2)
    (hs : (D * (D * r^(d+1) * f / B)) ^ (1 / ((d:ℝ)+1)) / 2 ≤ L) :
    (H/16 / B ^ (1 / ((d:ℝ)+1))) * (D * r^(d+1) * f)
      - D * r^(d+1) / (2*r) * (4 * V / r) * ε ≤
    D * r^(d+1) / (2*r) * (H / 4 * L - 4 * V * (ε / r)) := by
  rw [ic_weight_root hd hr hf hB he] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ H/4)) (le_refl _)) (by positivity))
  apply le_of_eq
  field_simp
  <;> ring

theorem ic_absorb_error {x y c : ℝ} (h : ∀ ε : ℝ, 0 < ε → x - c*ε ≤ y) : x ≤ y := by
  by_contra! hh
  let ε := (x-y) / (|c|+1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hh) (by positivity)
  have he : (|c|+1) * ε = x-y := mul_div_cancel₀ _ (by positivity)
  have hf := mul_le_mul_of_nonneg_right (le_abs_self c) hε.le
  linarith [h ε hε]

theorem ic_global_bound (hd : 1 ≤ d) {M B H : ℝ} (hB : 0 < B) (hH : 0 < H)
    (h : (H / 16 / B ^ (1 / ((d:ℝ)+1))) * B ≤ M) :
    B ≤ (16/H) ^ (1 + 1/(d:ℝ)) * M ^ (1 + 1/(d:ℝ)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (Nat.lt_of_succ_le hd)
  have hM : 0 ≤ M := (by positivity : 0 ≤ (H/16 / B ^ (1 / ((d:ℝ)+1))) * B).trans h
  have h₂ : B ^ (1 - 1 / ((d:ℝ)+1)) ≤ (16/H) * M := by
    rw [Real.rpow_sub hB,Real.rpow_one]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 16 / H))
    field_simp
  have h₃ := Real.rpow_le_rpow (by positivity) h₂ (by positivity : 0 ≤ 1 + 1/(d:ℝ))
  rw [← Real.rpow_mul hB.le, Real.mul_rpow (by positivity) hM,
    show (1 - 1 / ((d:ℝ)+1)) * (1 + 1/(d:ℝ)) = 1 by field_simp; ring,
    Real.rpow_one] at h₃
  exact h₃

#print axioms ic_cell_bound
#print axioms ic_global_bound
end KineticRiesz.Pro.IC
