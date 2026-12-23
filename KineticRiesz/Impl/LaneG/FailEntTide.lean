module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import KineticRiesz.Frozen.Shared.rieszForce

/-!
# th:failure (iv), node Fiv5f (part 1): invertibility of the tidal matrix (`s = 0`)

Source: sec:logpair, l.6666-6690: the leading term of the Schur complement is
`(2λh³/3N) D²K₀(D)[·, w]`, and "in coordinates `D = r e₁` the matrix, apart from `2r^{-3}`, is
`((w₁, -w_⊥ᵀ), (-w_⊥, -w₁ I))`; its square is block diagonal with blocks `|w|²` and
`w₁² I + w_⊥ w_⊥ᵀ`", which gives a uniform lower bound on the smallest singular value on
eq:anglelog (`|D| > δ`, `|D·w| > δ`, `|D|` bounded above).

Coordinate-free form proved here, for `K₀(x) = x/|x|²` (`rieszForce 0`):
* `rieszForce_zero_eq`: `rieszForce 0 = kZero`;
* `hasFDerivAt_kZero`: `DK₀(x)ξ = dkZero x ξ = ξ/|x|² - 2⟪x,ξ⟫x/|x|⁴` (`x ≠ 0`);
* `hasFDerivAt_dkZero`: `D²K₀(x)[ξ, w] = tideVec x w ξ`
  `= -2⟪x,w⟫/|x|⁴ ξ + (-2⟪w,ξ⟫/|x|⁴ + 8⟪x,ξ⟫⟪x,w⟫/|x|⁶) x - 2⟪x,ξ⟫/|x|⁴ w`;
* `norm_tideVec_ge`: `2|⟪x,w⟫|/|x|⁴ · |ξ| ≤ |D²K₀(x)[ξ,w]|` (the source's singular-value bound:
  `|w₁| = |D·w|/|D|`); via the identity
  `|v|² = 4⟪x,w⟫²|ξ|²/R⁴ + 4((⟪w,ξ⟫R - ⟪x,ξ⟫⟪x,w⟫)² + ⟪x,ξ⟫²(|w|²R - ⟪x,w⟫²))/R⁵`, `R = |x|²`.

UNCONDITIONAL. Proof-internal helpers for th:failure; no frozen statement.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open KineticRiesz
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `K₀(x) = x/|x|²`. -/
@[expose] def kZero (x : E) : E := (‖x‖ ^ 2)⁻¹ • x

/-- `DK₀(x)ξ`. -/
@[expose] def dkZero (x ξ : E) : E := (‖x‖ ^ 2)⁻¹ • ξ - (2 * ⟪x, ξ⟫ / (‖x‖ ^ 2) ^ 2) • x

/-- `D²K₀(x)[ξ, w]` (derivative of `DK₀(·)ξ` in the direction `w`). -/
@[expose] def tideVec (x w ξ : E) : E :=
  (-(2 * ⟪x, w⟫) / (‖x‖ ^ 2) ^ 2) • ξ +
    (-(2 * ⟪w, ξ⟫) / (‖x‖ ^ 2) ^ 2 + 8 * ⟪x, ξ⟫ * ⟪x, w⟫ / (‖x‖ ^ 2) ^ 3) • x +
    (-(2 * ⟪x, ξ⟫) / (‖x‖ ^ 2) ^ 2) • w

theorem rieszForce_zero_eq {d : ℕ} (x : Pos d) : rieszForce 0 x = kZero x := by
  simp only [rieszForce, kZero, zero_add]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem hasFDerivAt_kZero {x : E} (hx : x ≠ 0) :
    ∃ L : E →L[ℝ] E, HasFDerivAt (kZero (E := E)) L x ∧ ∀ ξ, L ξ = dkZero x ξ := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have h1 := (hasFDerivAt_id x).norm_sq
  have h2 := (hasFDerivAt_inv (𝕜 := ℝ) hx2).comp x h1
  have h3 := h2.smul (hasFDerivAt_id x)
  refine ⟨_, h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_), fun ξ => ?_⟩
  · simp [kZero]
  · simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
      Function.comp_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, id, dkZero]
    match_scalars <;> field_simp

theorem hasFDerivAt_dkZero {x : E} (hx : x ≠ 0) (ξ : E) :
    ∃ L : E →L[ℝ] E, HasFDerivAt (fun y : E => dkZero y ξ) L x ∧ ∀ w, L w = tideVec x w ξ := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have h1 := (hasFDerivAt_id x).norm_sq
  have hinv := (hasFDerivAt_inv (𝕜 := ℝ) hx2).comp x h1
  have hA := hinv.smul_const ξ
  have hq := (hasFDerivAt_inv (𝕜 := ℝ) (pow_ne_zero 2 hx2)).comp x (h1.pow 2)
  have hC := ((innerSL ℝ ξ).hasFDerivAt (x := x)).const_mul (2 : ℝ)
  have hD := (hC.mul hq).smul (hasFDerivAt_id x)
  have hE := hA.sub hD
  refine ⟨_, hE.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_), fun w => ?_⟩
  · simp only [dkZero, Pi.sub_apply, Pi.smul_apply', Pi.mul_apply, Function.comp_apply, id,
      innerSL_apply_apply, div_eq_mul_inv, real_inner_comm ξ y]
  · simp only [add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.toSpanSingleton_apply,
      Pi.mul_apply, Function.comp_apply, innerSL_apply_apply,
      smul_eq_mul, nsmul_eq_mul, id, tideVec, real_inner_comm w ξ, real_inner_comm x ξ]
    match_scalars
    all_goals field_simp
    ring

/-- The norm identity behind the singular-value bound. -/
theorem inner_self_tideVec (x w ξ : E) (hx : x ≠ 0) :
    ⟪tideVec x w ξ, tideVec x w ξ⟫ =
      4 * ⟪x, w⟫ ^ 2 * ‖ξ‖ ^ 2 / (‖x‖ ^ 2) ^ 4 +
        4 * ((⟪w, ξ⟫ * ‖x‖ ^ 2 - ⟪x, ξ⟫ * ⟪x, w⟫) ^ 2 +
          ⟪x, ξ⟫ ^ 2 * (‖w‖ ^ 2 * ‖x‖ ^ 2 - ⟪x, w⟫ ^ 2)) / (‖x‖ ^ 2) ^ 5 := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  simp only [tideVec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, real_inner_comm x ξ, real_inner_comm x w, real_inner_comm w ξ]
  field_simp
  ring

/-- Fiv5f-1: `2|⟪x,w⟫|/|x|⁴ · |ξ| ≤ |D²K₀(x)[ξ,w]|` (smallest singular value of the tidal
matrix, l.6683-6690). -/
theorem norm_tideVec_ge (x w ξ : E) (hx : x ≠ 0) :
    2 * |⟪x, w⟫| / ‖x‖ ^ 4 * ‖ξ‖ ≤ ‖tideVec x w ξ‖ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hR : 0 < ‖x‖ ^ 2 := by positivity
  have hcs : ⟪x, w⟫ ^ 2 ≤ ‖w‖ ^ 2 * ‖x‖ ^ 2 := by
    have := abs_real_inner_le_norm x w
    have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at h2
    nlinarith [h2]
  have key := inner_self_tideVec x w ξ hx
  rw [real_inner_self_eq_norm_sq] at key
  have hrest : 0 ≤ 4 * ((⟪w, ξ⟫ * ‖x‖ ^ 2 - ⟪x, ξ⟫ * ⟪x, w⟫) ^ 2 +
      ⟪x, ξ⟫ ^ 2 * (‖w‖ ^ 2 * ‖x‖ ^ 2 - ⟪x, w⟫ ^ 2)) / (‖x‖ ^ 2) ^ 5 := by
    have : 0 ≤ ‖w‖ ^ 2 * ‖x‖ ^ 2 - ⟪x, w⟫ ^ 2 := by linarith
    positivity
  have hsq : (2 * |⟪x, w⟫| / ‖x‖ ^ 4 * ‖ξ‖) ^ 2 = 4 * ⟪x, w⟫ ^ 2 * ‖ξ‖ ^ 2 / (‖x‖ ^ 2) ^ 4 := by
    rw [div_mul_eq_mul_div, div_pow, mul_pow, mul_pow, sq_abs, ← pow_mul, ← pow_mul]
    ring
  have hA : 0 ≤ 2 * |⟪x, w⟫| / ‖x‖ ^ 4 * ‖ξ‖ := by positivity
  by_contra hlt
  push Not at hlt
  have := mul_self_lt_mul_self (norm_nonneg _) hlt
  nlinarith [hsq, key, hrest]

end KineticRiesz.Impl.LaneG.FailEnt
