module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # lem:packet S-C3 (`b_star_absorption`), part 2: operator-norm estimates for the remainder terms of S-C2
Author: Lane Y (Claude Sonnet 5.5), 2026-12-15. Integration owner: H. Reviewer: Q.
Pure normed-space facts, no state or time dependence.  With `A = DE_v(Z_v)`, `e2 = D²E_v(Z_v)`, `e3 = D³E_v(Z_v)`,
`z1 = D Z_v`, `z2 = D² Z_v`, `z3 = D³ Z_v` the integrands of the S-C2 identities (source l.7409-7419) satisfy
* `‖A z2[h₁,h₂] + e2[z1 h₁, z1 h₂]‖ ≤ (‖A‖‖z2‖ + ‖e2‖‖z1‖²) ‖h₁‖‖h₂‖`,
* `‖A z3[h₁,h₂,h₃] + e2[z2[h₁,h₂], z1 h₃] + e2[z2[h₁,h₃], z1 h₂] + e2[z2[h₂,h₃], z1 h₁] + e3[z1 h₁, z1 h₂, z1 h₃]‖
   ≤ (‖A‖‖z3‖ + 3‖e2‖‖z2‖‖z1‖ + ‖e3‖‖z1‖³) ‖h₁‖‖h₂‖‖h₃‖`,
and a multilinear map is bounded by `K` once it is bounded by `K ∏‖h_i‖` on `![h₁,h₂]` (resp. `![h₁,h₂,h₃]`). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneY.Packet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem ml2_apply_le (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) V) (a b : V) :
    ‖f ![a, b]‖ ≤ ‖f‖ * (‖a‖ * ‖b‖) := by
  have h := f.le_opNorm ![a, b]
  simpa [Fin.prod_univ_two] using h

theorem ml3_apply_le (f : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) V) (a b c : V) :
    ‖f ![a, b, c]‖ ≤ ‖f‖ * (‖a‖ * (‖b‖ * ‖c‖)) := by
  have h := f.le_opNorm ![a, b, c]
  simpa [Fin.prod_univ_three, mul_assoc] using h

/-- A bilinear remainder is bounded by `K` once it is on all pairs. -/
theorem norm_ml2_le_of_apply (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) V) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ h1 h2 : V, ‖f ![h1, h2]‖ ≤ K * (‖h1‖ * ‖h2‖)) : ‖f‖ ≤ K := by
  refine f.opNorm_le_bound hK fun m => ?_
  have hm : m = ![m 0, m 1] := by
    ext i; fin_cases i <;> rfl
  rw [hm]
  simpa [Fin.prod_univ_two] using h (m 0) (m 1)

theorem norm_ml3_le_of_apply (f : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) V) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ h1 h2 h3 : V, ‖f ![h1, h2, h3]‖ ≤ K * (‖h1‖ * (‖h2‖ * ‖h3‖))) : ‖f‖ ≤ K := by
  refine f.opNorm_le_bound hK fun m => ?_
  have hm : m = ![m 0, m 1, m 2] := by
    ext i; fin_cases i <;> rfl
  rw [hm]
  simpa [Fin.prod_univ_three, mul_assoc] using h (m 0) (m 1) (m 2)

theorem phi2_norm_le (A z1 : V →L[ℝ] V) (e2 z2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) V)
    (h1 h2 : V) :
    ‖A (z2 ![h1, h2]) + e2 ![z1 h1, z1 h2]‖ ≤
      (‖A‖ * ‖z2‖ + ‖e2‖ * ‖z1‖ ^ 2) * (‖h1‖ * ‖h2‖) := by
  have t1 : ‖A (z2 ![h1, h2])‖ ≤ ‖A‖ * (‖z2‖ * (‖h1‖ * ‖h2‖)) :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ml2_apply_le z2 h1 h2) (norm_nonneg _))
  have t2 : ‖e2 ![z1 h1, z1 h2]‖ ≤ ‖e2‖ * (‖z1‖ ^ 2 * (‖h1‖ * ‖h2‖)) := by
    refine (ml2_apply_le e2 _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have a1 := z1.le_opNorm h1
    have a2 := z1.le_opNorm h2
    calc ‖z1 h1‖ * ‖z1 h2‖ ≤ (‖z1‖ * ‖h1‖) * (‖z1‖ * ‖h2‖) :=
          mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
      _ = ‖z1‖ ^ 2 * (‖h1‖ * ‖h2‖) := by ring
  calc ‖A (z2 ![h1, h2]) + e2 ![z1 h1, z1 h2]‖ ≤ ‖A (z2 ![h1, h2])‖ + ‖e2 ![z1 h1, z1 h2]‖ :=
        norm_add_le _ _
    _ ≤ ‖A‖ * (‖z2‖ * (‖h1‖ * ‖h2‖)) + ‖e2‖ * (‖z1‖ ^ 2 * (‖h1‖ * ‖h2‖)) := add_le_add t1 t2
    _ = _ := by ring

theorem phi3_norm_le (A z1 : V →L[ℝ] V) (e2 z2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) V)
    (e3 z3 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) V) (h1 h2 h3 : V) :
    ‖A (z3 ![h1, h2, h3]) + e2 ![z2 ![h1, h2], z1 h3] + e2 ![z2 ![h1, h3], z1 h2] +
        e2 ![z2 ![h2, h3], z1 h1] + e3 ![z1 h1, z1 h2, z1 h3]‖ ≤
      (‖A‖ * ‖z3‖ + 3 * (‖e2‖ * (‖z2‖ * ‖z1‖)) + ‖e3‖ * ‖z1‖ ^ 3) * (‖h1‖ * (‖h2‖ * ‖h3‖)) := by
  have t0 : ‖A (z3 ![h1, h2, h3])‖ ≤ ‖A‖ * (‖z3‖ * (‖h1‖ * (‖h2‖ * ‖h3‖))) :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ml3_apply_le z3 h1 h2 h3) (norm_nonneg _))
  have mid : ∀ (p q r : V), ‖e2 ![z2 ![p, q], z1 r]‖ ≤
      ‖e2‖ * (‖z2‖ * ‖z1‖) * (‖p‖ * (‖q‖ * ‖r‖)) := by
    intro p q r
    refine (ml2_apply_le e2 _ _).trans ?_
    have a1 : ‖z2 ![p, q]‖ ≤ ‖z2‖ * (‖p‖ * ‖q‖) := ml2_apply_le z2 p q
    have a2 : ‖z1 r‖ ≤ ‖z1‖ * ‖r‖ := z1.le_opNorm r
    calc ‖e2‖ * (‖z2 ![p, q]‖ * ‖z1 r‖) ≤ ‖e2‖ * ((‖z2‖ * (‖p‖ * ‖q‖)) * (‖z1‖ * ‖r‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = ‖e2‖ * (‖z2‖ * ‖z1‖) * (‖p‖ * (‖q‖ * ‖r‖)) := by ring
  have t1 := mid h1 h2 h3
  have t2 := mid h1 h3 h2
  have t3 := mid h2 h3 h1
  have t4 : ‖e3 ![z1 h1, z1 h2, z1 h3]‖ ≤ ‖e3‖ * ‖z1‖ ^ 3 * (‖h1‖ * (‖h2‖ * ‖h3‖)) := by
    refine (ml3_apply_le e3 _ _ _).trans ?_
    have a1 := z1.le_opNorm h1
    have a2 := z1.le_opNorm h2
    have a3 := z1.le_opNorm h3
    calc ‖e3‖ * (‖z1 h1‖ * (‖z1 h2‖ * ‖z1 h3‖))
        ≤ ‖e3‖ * ((‖z1‖ * ‖h1‖) * ((‖z1‖ * ‖h2‖) * (‖z1‖ * ‖h3‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul a1 (mul_le_mul a2 a3 (norm_nonneg _) (by positivity))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)) (norm_nonneg _)
      _ = ‖e3‖ * ‖z1‖ ^ 3 * (‖h1‖ * (‖h2‖ * ‖h3‖)) := by ring
  calc _ ≤ ‖A (z3 ![h1, h2, h3])‖ + ‖e2 ![z2 ![h1, h2], z1 h3]‖ + ‖e2 ![z2 ![h1, h3], z1 h2]‖ +
        ‖e2 ![z2 ![h2, h3], z1 h1]‖ + ‖e3 ![z1 h1, z1 h2, z1 h3]‖ := by
        have n2 := fun a b : V => norm_add_le a b
        have n3 := fun a b c : V => (norm_add_le (a + b) c).trans (add_le_add (n2 a b) le_rfl)
        have n4 := fun a b c d : V => (norm_add_le (a + b + c) d).trans (add_le_add (n3 a b c) le_rfl)
        exact (norm_add_le _ _).trans (add_le_add (n4 _ _ _ _) le_rfl)
    _ ≤ ‖A‖ * (‖z3‖ * (‖h1‖ * (‖h2‖ * ‖h3‖))) + ‖e2‖ * (‖z2‖ * ‖z1‖) * (‖h1‖ * (‖h2‖ * ‖h3‖)) +
        ‖e2‖ * (‖z2‖ * ‖z1‖) * (‖h1‖ * (‖h3‖ * ‖h2‖)) + ‖e2‖ * (‖z2‖ * ‖z1‖) * (‖h2‖ * (‖h3‖ * ‖h1‖)) +
        ‖e3‖ * ‖z1‖ ^ 3 * (‖h1‖ * (‖h2‖ * ‖h3‖)) :=
        add_le_add (add_le_add (add_le_add (add_le_add t0 t1) t2) t3) t4
    _ = _ := by ring

/-- `‖L‖ ≤ ‖L - c • id‖ + c` for `c ≥ 0` (the shift of the first derivative by `(1 - u/τ) I`). -/
theorem norm_le_shift_add (L : V →L[ℝ] V) {c : ℝ} (hc : 0 ≤ c) :
    ‖L‖ ≤ ‖L - c • ContinuousLinearMap.id ℝ V‖ + c := by
  calc ‖L‖ = ‖(L - c • ContinuousLinearMap.id ℝ V) + c • ContinuousLinearMap.id ℝ V‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖L - c • ContinuousLinearMap.id ℝ V‖ + ‖c • ContinuousLinearMap.id ℝ V‖ := norm_add_le _ _
    _ ≤ ‖L - c • ContinuousLinearMap.id ℝ V‖ + c := by
        refine add_le_add_right ?_ _
        calc ‖c • ContinuousLinearMap.id ℝ V‖ = c * ‖ContinuousLinearMap.id ℝ V‖ := by
              rw [norm_smul, Real.norm_of_nonneg hc]
          _ ≤ c * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hc
          _ = c := mul_one c

end KineticRiesz.Impl.LaneY.Packet

end
