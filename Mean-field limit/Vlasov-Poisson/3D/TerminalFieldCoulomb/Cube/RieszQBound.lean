import Mathlib
import TerminalFieldCoulomb.Frozen.Space

/-!
# The deterministic Hölder step of `cube_riesz_repr` (manuscript the corresponding source passage)

For `Q_{s,t}(x) = N⁻¹ ∑ᵢ 𝔼_{Zᵢ(s)}[(Jᵢ cᵢ) φ_a(x - Y_t^i)]` with `|Jᵢ| ≤ C_T τ`, write
`wᵢ(x) = 𝔼 φ_a(x - Y_t^i) ≥ 0` (unit mass) and `A_{s,t} = N⁻¹ ∑ᵢ wᵢ`.  The source bound
`|Q(x)|^p ≤ (C_T τ)^p A(x)^{p-1} N⁻¹ ∑ᵢ |cᵢ|^p wᵢ(x)` (Hölder for the positive measure of the
summands) and its integrated form under `A ≤ 2C₁` are proved here for abstract weights `wᵢ` and a
field `Q` obeying the pointwise bound `|Q(x)| ≤ K N⁻¹ ∑ᵢ wᵢ(x) |cᵢ|`.

The probabilistic inputs (the pointwise bound from `pres_first_variation`, unit mass of `wᵢ` by
Fubini, `A_{s,t} ≤ 2C₁` from `cube_occupation`) and the Riesz identity `(cube:Riesz)` itself are
not part of this file; the `cube_riesz_repr` is not claimed.

* `cube_riesz_holder_point`: `(N⁻¹∑ wᵢzᵢ)^p ≤ (N⁻¹∑ wᵢ)^{p-1} N⁻¹∑ wᵢ zᵢ^p`;
* `cube_riesz_Q_lintegral`: `∫ |Q|^p ≤ K^p A^{p-1} N⁻¹ ∑ |cᵢ|^p`;
* `cube_riesz_Q_bound`: `‖Q‖_p ≤ K A^{1-1/p} (N⁻¹ ∑ |cᵢ|^p)^{1/p}`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory
open scoped ENNReal

/-- Weighted Hölder (power mean) for nonnegative weights:
`(N⁻¹∑ wᵢzᵢ)^p ≤ (N⁻¹∑ wᵢ)^{p-1} N⁻¹∑ wᵢ zᵢ^p` for `p ≥ 1`. -/
theorem cube_riesz_holder_point {N : ℕ} (w z : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, 0 ≤ z i) {p : ℝ} (hp : 1 ≤ p) :
    ((N : ℝ)⁻¹ * ∑ i, w i * z i) ^ p ≤
      ((N : ℝ)⁻¹ * ∑ i, w i) ^ (p - 1) * ((N : ℝ)⁻¹ * ∑ i, w i * z i ^ p) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  set S := ∑ i, w i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hw i
  rcases hS0.eq_or_lt with hS0 | hSpos
  · have hw0 : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw j).1 hS0.symm i (Finset.mem_univ _)
    simp [hw0, Real.zero_rpow hp0.ne']
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp [hS] at hSpos
    · exact_mod_cast h
  set m : ℝ := (N : ℝ)⁻¹ with hm
  have hm0 : 0 < m := inv_pos.2 hN
  have hT0 : 0 ≤ ∑ i, w i * z i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hz i)
  have hU0 : 0 ≤ ∑ i, w i * z i ^ p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hz i) _)
  have key := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun i => w i / S) z
    (fun i _ => div_nonneg (hw i) hS0) (by rw [← Finset.sum_div, div_self hSpos.ne'])
    (fun i _ => hz i) hp
  have e1 : ∑ i, w i / S * z i = (∑ i, w i * z i) / S := by
    rw [Finset.sum_div]; congr 1; funext i; ring
  have e2 : ∑ i, w i / S * z i ^ p = (∑ i, w i * z i ^ p) / S := by
    rw [Finset.sum_div]; congr 1; funext i; ring
  rw [e1, e2, Real.div_rpow hT0 hS0] at key
  have key2 : (∑ i, w i * z i) ^ p ≤ S ^ (p - 1) * ∑ i, w i * z i ^ p := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hSpos p) hSpos] at key
    rw [Real.rpow_sub_one hSpos.ne']
    calc (∑ i, w i * z i) ^ p = (∑ i, w i * z i) ^ p * S / S := by field_simp
      _ ≤ (∑ i, w i * z i ^ p) * S ^ p / S := by gcongr
      _ = S ^ p / S * ∑ i, w i * z i ^ p := by ring
  rw [Real.mul_rpow hm0.le hT0, Real.mul_rpow hm0.le hS0, Real.rpow_sub_one hm0.ne' p]
  calc m ^ p * (∑ i, w i * z i) ^ p ≤ m ^ p * (S ^ (p - 1) * ∑ i, w i * z i ^ p) := by gcongr
    _ = m ^ p / m * S ^ (p - 1) * (m * ∑ i, w i * z i ^ p) := by field_simp

/-- Integrated Hölder bound (the corresponding source passage): if `|Q(x)| ≤ K N⁻¹ ∑ᵢ wᵢ(x)|cᵢ|` with nonnegative weights
of mass at most one and `N⁻¹ ∑ᵢ wᵢ ≤ A`, then `∫ |Q|^p ≤ K^p A^{p-1} N⁻¹ ∑ᵢ |cᵢ|^p`. -/
theorem cube_riesz_Q_lintegral {N : ℕ} (w : Fin N → Space → ℝ) (hw0 : ∀ i x, 0 ≤ w i x)
    (hwm : ∀ i, AEMeasurable (w i)) (hw1 : ∀ i, ∫⁻ x, ENNReal.ofReal (w i x) ≤ 1) {A : ℝ}
    (hA : ∀ x, (N : ℝ)⁻¹ * ∑ i, w i x ≤ A) (c : Fin N → Space) {Q : Space → Space} {K : ℝ}
    (hK : 0 ≤ K) (hQ : ∀ x, ‖Q x‖ ≤ K * ((N : ℝ)⁻¹ * ∑ i, w i x * ‖c i‖)) {p : ℝ}
    (hp : 1 ≤ p) :
    ∫⁻ x, ‖Q x‖ₑ ^ p ≤ ENNReal.ofReal (K ^ p * A ^ (p - 1) * ((N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p)) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hm0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hmw : ∀ x, 0 ≤ (N : ℝ)⁻¹ * ∑ i, w i x := fun x =>
    mul_nonneg hm0 (Finset.sum_nonneg fun i _ => hw0 i x)
  have hA0 : 0 ≤ A := (hmw 0).trans (hA 0)
  set k : ℝ := K ^ p * A ^ (p - 1) * (N : ℝ)⁻¹ with hk
  have hk0 : 0 ≤ k := by positivity
  have hpt : ∀ x, ‖Q x‖ₑ ^ p ≤
      ENNReal.ofReal k * ∑ i, ENNReal.ofReal (‖c i‖ ^ p) * ENNReal.ofReal (w i x) := by
    intro x
    have h1 : ‖Q x‖ ^ p ≤ k * ∑ i, ‖c i‖ ^ p * w i x := by
      calc ‖Q x‖ ^ p ≤ (K * ((N : ℝ)⁻¹ * ∑ i, w i x * ‖c i‖)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (hQ x) hp0.le
        _ = K ^ p * ((N : ℝ)⁻¹ * ∑ i, w i x * ‖c i‖) ^ p :=
            Real.mul_rpow hK (mul_nonneg hm0 (Finset.sum_nonneg fun i _ =>
              mul_nonneg (hw0 i x) (norm_nonneg _)))
        _ ≤ K ^ p * (((N : ℝ)⁻¹ * ∑ i, w i x) ^ (p - 1) *
              ((N : ℝ)⁻¹ * ∑ i, w i x * ‖c i‖ ^ p)) := by
            gcongr
            exact cube_riesz_holder_point (fun i => w i x) (fun i => ‖c i‖) (fun i => hw0 i x)
              (fun i => norm_nonneg _) hp
        _ ≤ K ^ p * (A ^ (p - 1) * ((N : ℝ)⁻¹ * ∑ i, w i x * ‖c i‖ ^ p)) := by
            gcongr
            all_goals first
              | exact hA x
              | exact hmw x
              | linarith
              | exact mul_nonneg hm0 (Finset.sum_nonneg fun i _ =>
                  mul_nonneg (hw0 i x) (Real.rpow_nonneg (norm_nonneg _) _))
        _ = k * ∑ i, ‖c i‖ ^ p * w i x := by
            rw [hk]; simp_rw [mul_comm (w _ x)]; ring
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hk0, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 i x)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ∫⁻ x, ‖Q x‖ₑ ^ p
      ≤ ∫⁻ x, ENNReal.ofReal k * ∑ i, ENNReal.ofReal (‖c i‖ ^ p) * ENNReal.ofReal (w i x) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal k * ∑ i, ENNReal.ofReal (‖c i‖ ^ p) * ∫⁻ x, ENNReal.ofReal (w i x) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ fun i _ => ((hwm i).ennreal_ofReal).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal k * ∑ i, ENNReal.ofReal (‖c i‖ ^ p) := by
        gcongr with i
        exact mul_le_of_le_one_right bot_le (hw1 i)
    _ = ENNReal.ofReal (K ^ p * A ^ (p - 1) * ((N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _,
          ← ENNReal.ofReal_mul hk0, hk]
        ring_nf

/-- `‖Q‖_p ≤ K A^{1-1/p} (N⁻¹ ∑ᵢ |cᵢ|^p)^{1/p}` (the corresponding source passage; with `K = C_T τ`, `A = 2C₁`). -/
theorem cube_riesz_Q_bound {N : ℕ} (w : Fin N → Space → ℝ) (hw0 : ∀ i x, 0 ≤ w i x)
    (hwm : ∀ i, AEMeasurable (w i)) (hw1 : ∀ i, ∫⁻ x, ENNReal.ofReal (w i x) ≤ 1) {A : ℝ}
    (hA : ∀ x, (N : ℝ)⁻¹ * ∑ i, w i x ≤ A) (c : Fin N → Space) {Q : Space → Space} {K : ℝ}
    (hK : 0 ≤ K) (hQ : ∀ x, ‖Q x‖ ≤ K * ((N : ℝ)⁻¹ * ∑ i, w i x * ‖c i‖)) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm' Q p volume ≤
      ENNReal.ofReal (K * A ^ (1 - 1 / p) * ((N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p) ^ (1 / p)) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hA0 : 0 ≤ A := (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => hw0 i 0)).trans (hA 0)
  have hM0 : 0 ≤ (N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have h := cube_riesz_Q_lintegral w hw0 hwm hw1 hA c hK hQ hp
  unfold eLpNorm'
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  rw [Real.mul_rpow (by positivity) hM0, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hK, ← Real.rpow_mul hA0, mul_one_div_cancel hp0.ne', Real.rpow_one]
  congr 2
  field_simp

end TerminalFieldCoulomb.Cube
