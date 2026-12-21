module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# lem:local, node N2: inverse of `Q_u = D_v X_{u,t}` near `-τ I` (internal helper by lane D)

Source: the proof of lem:local, l.9681-9684:
"if `C|λ|Mτ²` is sufficiently small, `q ≤ 2` and `‖Q_u^{-1}‖ ≤ 2/τ`,
`‖D_v Q_u^{-1}‖ ≤ ‖Q_u^{-1}‖² ‖R_u‖`".

* `qinv_isUnit_norm_le`: `‖Q + τ I‖ ≤ τ/2` (with `τ > 0`) implies that `Q` is invertible and
  `‖Q⁻¹‖ ≤ 2/τ`. Proof by the Neumann series for `Q = -τ (1 - A)`, `A = τ⁻¹ (Q + τ I)`, `‖A‖ ≤ 1/2`.
* `hasFDerivAt_inverse_comp_norm_le`: a differentiable family of invertible operators has
  differentiable inverse, with derivative norm at most `‖Q⁻¹‖² ‖DQ‖`.

Proof-internal helpers; no frozen statement.
-/

set_option autoImplicit false

public section

open ContinuousLinearMap

namespace KineticRiesz.Impl.LaneD.QInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If `‖Q + τ I‖ ≤ τ/2` with `τ > 0`, then `Q` is invertible and `‖Q⁻¹‖ ≤ 2/τ`. -/
theorem qinv_isUnit_norm_le {Q : E →L[ℝ] E} {τ : ℝ} (hτ : 0 < τ)
    (hQ : ‖Q + τ • (1 : E →L[ℝ] E)‖ ≤ τ / 2) :
    IsUnit Q ∧ ‖Ring.inverse Q‖ ≤ 2 / τ := by
  set A : E →L[ℝ] E := τ⁻¹ • (Q + τ • (1 : E →L[ℝ] E)) with hAdef
  have hA : ‖A‖ ≤ 1 / 2 := by
    rw [hAdef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hτ)]
    calc τ⁻¹ * ‖Q + τ • (1 : E →L[ℝ] E)‖ ≤ τ⁻¹ * (τ / 2) :=
          mul_le_mul_of_nonneg_left hQ (inv_pos.2 hτ).le
      _ = 1 / 2 := by field_simp
  have hA1 : ‖A‖ < 1 := by linarith
  have hQeq : Q = (-τ) • (1 - A) := by
    rw [hAdef, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hτ.ne', neg_smul, neg_smul,
      one_smul]
    abel
  set S : E →L[ℝ] E := ∑' n : ℕ, A ^ n with hS
  set P : E →L[ℝ] E := (-τ⁻¹) • S with hP
  have hcoef : (-τ) * (-τ⁻¹) = 1 := by rw [neg_mul_neg, mul_inv_cancel₀ hτ.ne']
  have hcoef' : (-τ⁻¹) * (-τ) = 1 := by rw [neg_mul_neg, inv_mul_cancel₀ hτ.ne']
  have h1 : Q * P = 1 := by
    rw [hQeq, hP, smul_mul_smul_comm, hcoef, one_smul, hS, mul_neg_geom_series A hA1]
  have h2 : P * Q = 1 := by
    rw [hQeq, hP, smul_mul_smul_comm, hcoef', one_smul, hS, geom_series_mul_neg A hA1]
  let u : (E →L[ℝ] E)ˣ := ⟨Q, P, h1, h2⟩
  have hu : (u : E →L[ℝ] E) = Q := rfl
  refine ⟨⟨u, hu⟩, ?_⟩
  rw [← hu, Ring.inverse_unit]
  show ‖P‖ ≤ 2 / τ
  have h1n : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := norm_id_le
  have hgeo := tsum_geometric_le_of_norm_lt_one A hA1
  have hinv : (1 - ‖A‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [hP, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hτ)]
  calc τ⁻¹ * ‖S‖ ≤ τ⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left (by rw [hS]; linarith) (inv_pos.2 hτ).le
    _ = 2 / τ := by ring

/-- Derivative of the inverse of a differentiable family of invertible operators:
`‖D(Q⁻¹)‖ ≤ ‖Q⁻¹‖² ‖DQ‖`. -/
theorem hasFDerivAt_inverse_comp_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : X → E →L[ℝ] E} {DQ : X →L[ℝ] E →L[ℝ] E} {x : X} (hQ : HasFDerivAt Q DQ x)
    (hu : IsUnit (Q x)) :
    ∃ D : X →L[ℝ] E →L[ℝ] E, HasFDerivAt (fun y => Ring.inverse (Q y)) D x ∧
      ‖D‖ ≤ ‖Ring.inverse (Q x)‖ ^ 2 * ‖DQ‖ := by
  obtain ⟨u, hu⟩ := hu
  have hinv : HasFDerivAt (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E)
      (-mulLeftRight ℝ (E →L[ℝ] E) ↑u⁻¹ ↑u⁻¹) (Q x) := by
    rw [← hu]; exact hasFDerivAt_ringInverse u
  refine ⟨(-mulLeftRight ℝ (E →L[ℝ] E) ↑u⁻¹ ↑u⁻¹).comp DQ, hinv.comp x hQ, ?_⟩
  rw [← hu, Ring.inverse_unit]
  calc ‖(-mulLeftRight ℝ (E →L[ℝ] E) ↑u⁻¹ ↑u⁻¹).comp DQ‖
      ≤ ‖-mulLeftRight ℝ (E →L[ℝ] E) ↑u⁻¹ ↑u⁻¹‖ * ‖DQ‖ := opNorm_comp_le _ _
    _ ≤ (‖(↑u⁻¹ : E →L[ℝ] E)‖ * ‖(↑u⁻¹ : E →L[ℝ] E)‖) * ‖DQ‖ := by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right
          (opNorm_mulLeftRight_apply_apply_le ℝ (E →L[ℝ] E) _ _) (norm_nonneg DQ)
    _ = ‖(↑u⁻¹ : E →L[ℝ] E)‖ ^ 2 * ‖DQ‖ := by ring

end KineticRiesz.Impl.LaneD.QInverse
