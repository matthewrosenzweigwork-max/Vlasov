module
public import KineticRiesz.Ext.KRCycles.Tests
public import KineticRiesz.LaneG.RoundParams
public section
noncomputable section

namespace KRCycles
open MeasureTheory Function Set Filter Topology Real
open KineticRiesz.Impl.LaneG.Round
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {n : ℕ}

theorem cycle_rate (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    (∏ j ∈ Finset.range n, ((ENNReal.ofReal R + 2 * (j : ℝ≥0∞)) / (2 * (j : ℝ≥0∞) + 1))) ≤
      ENNReal.ofReal (Real.exp ((R-1) * (1 + Real.log n))) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (prod_one_add_div_odd_le hR n))
  have hn (j : ℕ) : 0 ≤ 1 + (R - 1) / (2 * (j : ℝ) + 1) :=
    add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hR) (by positivity))
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => hn j)]
  exact le_of_eq (Finset.prod_congr rfl fun j _ => by
    have e : 1 + (R - 1) / (2 * (j : ℝ) + 1) = (R + 2*j) / (2 * j + 1) := by
      field_simp
      ring
    rw [e, ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_add (zero_le_one.trans hR) (by positivity),
        ENNReal.ofReal_add (by positivity) zero_le_one]
    simp [ENNReal.ofReal_mul])

theorem exp_bound {δ R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    (ENNReal.ofReal (Real.exp (δ * (2*n : ℕ))))^2 *
      (ENNReal.ofReal (Real.exp δ) ^ (2*n) *
        ∏ j ∈ Finset.range n, ((ENNReal.ofReal R + 2 * (j : ℝ≥0∞)) / (2 * (j : ℝ≥0∞) + 1))) ≤
    ENNReal.ofReal (Real.exp (3 * δ * (2*n : ℕ) + (R-1) * (1 + Real.log n))) := by
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (cycle_rate n hR))).trans ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply le_of_eq
  congr 2
  push_cast
  ring

theorem entropy_rate {δ p : ℝ} (hδ : 0 < δ) (hp : p < 1) :
    ∀ᶠ n : ℕ in atTop, (((2*n : ℕ) : ℝ)^p - 1) * (1 + Real.log n) ≤ δ * (2*n : ℕ) := by
  have h := (tendsto_nat_rpow_mul_one_add_log_pow (show p - 1 < 0 by linarith) 1).eventually
    (gt_mem_nhds hδ)
  filter_upwards [(show Tendsto (fun n : ℕ => 2*n) atTop atTop from 
    tendsto_id.const_mul_atTop' (by decide : 1 ≤ (2 : ℕ))).eventually h,
    eventually_ge_atTop 1] with n h1 hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : 0 < ((2*n : ℕ) : ℝ) := by positivity
  have hh : (((2*n : ℕ) : ℝ) ^ (p-1)) * (1 + Real.log (2*n : ℕ)) ^ 1 < δ := h1
  rw [pow_one, Real.rpow_sub hn2, Real.rpow_one, div_mul_eq_mul_div, div_lt_iff₀ hn2] at hh
  refine le_trans ?_ hh.le
  have hlog : Real.log n ≤ Real.log (2*n : ℕ) := Real.log_le_log (by linarith) (by exact_mod_cast
    (show n ≤ 2*n by omega))
  exact mul_le_mul (sub_le_self _ zero_le_one) (by linarith) (by linarith [Real.log_nonneg hn1])
    (by positivity)

structure Branch (Q : Measure (Fin (2*n) → α)) (P : Measure α) (δ p : ℝ) : Prop where
  evidence : ∃ J : Measure (α × α),
    Bounds J P (ENNReal.ofReal (Real.exp δ)) (ENNReal.ofReal (((2*n : ℕ) : ℝ)^p)) ∧
    Q ≤ ENNReal.ofReal (Real.exp (δ * (2*n : ℕ))) • (Measure.pi (fun _ : Fin n => J)).map pack

theorem Branch.avg {Q : Measure (Fin (2*n) → α)} {P : Measure α} [IsProbabilityMeasure P]
    {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) (hn : 1 ≤ n)
    (h : Branch Q P δ p)
    (hr : (((2*n : ℕ) : ℝ)^p - 1) * (1 + Real.log n) ≤ δ * (2*n : ℕ))
    {g : (Fin (2*n) → α) → ℝ≥0∞} (hg : Measurable g) :
    2 * (∫⁻ x, KRCycles.avg g x ∂Q) ≤ (∫⁻ x, g x ^ 2 ∂(Measure.pi fun _ => P)) +
      ENNReal.ofReal (Real.exp (4 * δ * (2*n : ℕ))) := by
  obtain ⟨J,hJ,hQ⟩ := h.evidence
  have hR : 1 ≤ ((2*n : ℕ) : ℝ)^p :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ 2*n by omega)) hp
  have h1 : 1 ≤ ENNReal.ofReal (Real.exp δ) := by
    exact_mod_cast (ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr hδ.le))
  refine (avg_bound P J hJ h1 ENNReal.ofReal_ne_top (ENNReal.one_le_ofReal.mpr hR)
    ENNReal.ofReal_ne_top Q hQ hg).trans (add_le_add le_rfl ?_)
  exact (exp_bound hR n).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))

end KRCycles
end
