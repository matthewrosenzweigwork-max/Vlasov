module

public import KineticRiesz.Impl.LaneH.KernelField
public import KineticRiesz.LaneG.FailureKernel
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# th:failure (iv), node Fiv5b-3a: pointwise cancellation bounds for the internal force derivatives

Source: sec:logpair, l.6546-6566. With `K = K₀ = rieszForce 0`, `Y = y + e`, a unit directional derivative `∂`:
`κ⁻¹∂I = DK(Y)∂e + (DK(Y) − DK(y))∂y` and
`κ⁻¹∂²I = DK(Y)∂²e + (DK(Y) − DK(y))∂²y + (D²K(Y) − D²K(y))[∂y,∂y] + 2D²K(Y)[∂y,∂e] + D²K(Y)[∂e,∂e]`.
"Use `|D^j K(y)| ≤ C_j |y|^{-1-j}`, `|e| = o(|y|)` ... By eq:logcrude it follows that
`|∂I − κDK(Y)∂e| ≤ CMN²|e|`, `|∂²I − κDK(Y)∂²e| ≤ CM(N⁴|e| + N²|∂e| + |∂e|²/|y|)`" (with `κ|y|⁻² ≤ CM`).
Here the remainders (everything except the `DK(Y)∂^j e` terms) are bounded as pure normed-space inequalities;
`|e| = o(|y|)` is used in the form `‖e‖ ≤ ‖y‖/2`, and eq:logcrude in the form `‖∂y‖, ‖∂²y‖ ≤ c N² ‖y‖`.
`D²K` is written as `iteratedFDeriv ℝ 2 K` evaluated at `![u, v]` (`= fderiv (fderiv K) · u v`,
Mathlib `iteratedFDeriv_two_apply`). The factor `κ` and `κ|y|⁻² ≤ CM` are applied by the consumer (N3).

* `exists_kZero_bounds`: `‖D^j K₀(y)‖ ≤ C ‖y‖^{-1-j}`, `j = 1, 2, 3` (H's staged
  `exists_norm_iteratedFDeriv_rieszForce_le`, provenance H).
* `norm_ge_of_mem_segment`, `dK_sub_le`, `d2K_sub_le`, `dK_near_le`, `d2K_near_le`;
* `cancel1_le`, `cancel2_le` (the two remainders), `cancel1_logcrude_le`, `cancel2_logcrude_le` (source form).

UNCONDITIONAL. Author F. Consumers: Fiv5b-3b (E1), Fiv5b-3c (E2), Fiv5d (|∂e| ≤ CN⁴⁰ h t²).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.FailEnt

open Set KineticRiesz

variable {d : ℕ}

/-- Derivative bounds of `K₀ = rieszForce 0` up to order 3. -/
theorem exists_kZero_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Pos d, y ≠ 0 →
      ‖fderiv ℝ (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 2)⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 3)⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 4)⁻¹ := by
  obtain ⟨C₁, hC₁, h₁⟩ := Impl.LaneH.exists_norm_iteratedFDeriv_rieszForce_le (d := d) 0 1
  obtain ⟨C₂, hC₂, h₂⟩ := Impl.LaneH.exists_norm_iteratedFDeriv_rieszForce_le (d := d) 0 2
  obtain ⟨C₃, hC₃, h₃⟩ := Impl.LaneH.exists_norm_iteratedFDeriv_rieszForce_le (d := d) 0 3
  have hpow : ∀ (y : Pos d) (k : ℕ), ‖y‖ ^ (-((0 : ℝ) + 1 + (k : ℝ))) = (‖y‖ ^ (k + 1))⁻¹ := by
    intro y k
    rw [Real.rpow_neg (norm_nonneg y), show (0 : ℝ) + 1 + (k : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  refine ⟨max C₁ (max C₂ C₃), le_max_of_le_left hC₁, fun y hy => ⟨?_, ?_, ?_⟩⟩
  · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    have := h₁ y hy
    rw [hpow y 1] at this
    exact this.trans (by gcongr; exact le_max_left _ _)
  · have := h₂ y hy
    rw [hpow y 2] at this
    exact this.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · have := h₃ y hy
    rw [hpow y 3] at this
    exact this.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

theorem norm_ge_of_mem_segment {y e z : Pos d} (he : ‖e‖ ≤ ‖y‖ / 2) (hz : z ∈ segment ℝ y (y + e)) :
    ‖y‖ / 2 ≤ ‖z‖ := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  have h1 : ‖θ • (y + e - y)‖ ≤ ‖e‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have h2 := norm_sub_norm_le y (-(θ • (y + e - y)))
  rw [sub_neg_eq_add, norm_neg] at h2
  linarith

theorem ne_zero_of_mem_segment {y e z : Pos d} (hy : y ≠ 0) (he : ‖e‖ ≤ ‖y‖ / 2)
    (hz : z ∈ segment ℝ y (y + e)) : z ≠ 0 := by
  have := norm_ge_of_mem_segment he hz
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  intro h
  rw [h, norm_zero] at this
  linarith

theorem contDiffAt_kZero {z : Pos d} (hz : z ≠ 0) : ContDiffAt ℝ 3 (rieszForce (d := d) 0) z :=
  Failure.contDiffAt_rieszForce_top 0 hz

/-- At a point of norm at least `‖y‖/2`: `‖z‖^{-k} ≤ 2^k ‖y‖^{-k}`. -/
theorem inv_pow_half_le {y z : Pos d} (hy : y ≠ 0) (hz : ‖y‖ / 2 ≤ ‖z‖) (k : ℕ) :
    (‖z‖ ^ k)⁻¹ ≤ 2 ^ k * (‖y‖ ^ k)⁻¹ := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h2 : 0 < ‖y‖ / 2 := by positivity
  calc (‖z‖ ^ k)⁻¹ ≤ ((‖y‖ / 2) ^ k)⁻¹ := by gcongr
    _ = 2 ^ k * (‖y‖ ^ k)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]

/-- `‖D²K(Y)[u,v]‖ ≤ ‖D²K(Y)‖ ‖u‖ ‖v‖`. -/
theorem norm_iteratedFDeriv_two_apply_le (f : Pos d → Pos d) (z u v : Pos d) :
    ‖iteratedFDeriv ℝ 2 f z ![u, v]‖ ≤ ‖iteratedFDeriv ℝ 2 f z‖ * ‖u‖ * ‖v‖ := by
  have h := (iteratedFDeriv ℝ 2 f z).le_opNorm ![u, v]
  simpa [Fin.prod_univ_two, mul_assoc] using h

section Bounds

variable {C : ℝ} (hC0 : 0 ≤ C)
  (hC : ∀ y : Pos d, y ≠ 0 →
      ‖fderiv ℝ (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 2)⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 3)⁻¹ ∧
      ‖iteratedFDeriv ℝ 3 (rieszForce (d := d) 0) y‖ ≤ C * (‖y‖ ^ 4)⁻¹)
include hC0 hC

theorem dK_near_le {y e : Pos d} (hy : y ≠ 0) (he : ‖e‖ ≤ ‖y‖ / 2) :
    ‖fderiv ℝ (rieszForce (d := d) 0) (y + e)‖ ≤ 4 * C * (‖y‖ ^ 2)⁻¹ := by
  have hmem : y + e ∈ segment ℝ y (y + e) := right_mem_segment ℝ y (y + e)
  have hn := norm_ge_of_mem_segment he hmem
  calc _ ≤ C * (‖y + e‖ ^ 2)⁻¹ := (hC _ (ne_zero_of_mem_segment hy he hmem)).1
    _ ≤ C * (2 ^ 2 * (‖y‖ ^ 2)⁻¹) := by gcongr; exact inv_pow_half_le hy hn 2
    _ = 4 * C * (‖y‖ ^ 2)⁻¹ := by ring

theorem d2K_near_le {y e : Pos d} (hy : y ≠ 0) (he : ‖e‖ ≤ ‖y‖ / 2) :
    ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) (y + e)‖ ≤ 8 * C * (‖y‖ ^ 3)⁻¹ := by
  have hmem : y + e ∈ segment ℝ y (y + e) := right_mem_segment ℝ y (y + e)
  have hn := norm_ge_of_mem_segment he hmem
  calc _ ≤ C * (‖y + e‖ ^ 3)⁻¹ := (hC _ (ne_zero_of_mem_segment hy he hmem)).2.1
    _ ≤ C * (2 ^ 3 * (‖y‖ ^ 3)⁻¹) := by gcongr; exact inv_pow_half_le hy hn 3
    _ = 8 * C * (‖y‖ ^ 3)⁻¹ := by ring

/-- `‖DK(y+e) − DK(y)‖ ≤ 8C ‖y‖⁻³ ‖e‖` (mean value along the segment, which stays at norm `≥ ‖y‖/2`). -/
theorem dK_sub_le {y e : Pos d} (hy : y ≠ 0) (he : ‖e‖ ≤ ‖y‖ / 2) :
    ‖fderiv ℝ (rieszForce (d := d) 0) (y + e) - fderiv ℝ (rieszForce (d := d) 0) y‖ ≤
      8 * C * (‖y‖ ^ 3)⁻¹ * ‖e‖ := by
  have h := (convex_segment y (y + e)).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ (rieszForce (d := d) 0)) (C := 8 * C * (‖y‖ ^ 3)⁻¹)
    (fun z hz => ((contDiffAt_kZero (ne_zero_of_mem_segment hy he hz)).fderiv_right
      (m := 2) (by norm_num)).differentiableAt (by norm_num))
    (fun z hz => by
      have hn := norm_ge_of_mem_segment he hz
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
      calc _ ≤ C * (‖z‖ ^ 3)⁻¹ := (hC _ (ne_zero_of_mem_segment hy he hz)).2.1
        _ ≤ C * (2 ^ 3 * (‖y‖ ^ 3)⁻¹) := by gcongr; exact inv_pow_half_le hy hn 3
        _ = 8 * C * (‖y‖ ^ 3)⁻¹ := by ring)
    (left_mem_segment ℝ y (y + e)) (right_mem_segment ℝ y (y + e))
  simpa only [add_sub_cancel_left] using h

/-- `‖D²K(y+e) − D²K(y)‖ ≤ 16C ‖y‖⁻⁴ ‖e‖`. -/
theorem d2K_sub_le {y e : Pos d} (hy : y ≠ 0) (he : ‖e‖ ≤ ‖y‖ / 2) :
    ‖iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) (y + e) -
        iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y‖ ≤ 16 * C * (‖y‖ ^ 4)⁻¹ * ‖e‖ := by
  have h := (convex_segment y (y + e)).norm_image_sub_le_of_norm_fderiv_le
    (f := iteratedFDeriv ℝ 2 (rieszForce (d := d) 0)) (C := 16 * C * (‖y‖ ^ 4)⁻¹)
    (fun z hz => ((contDiffAt_kZero (ne_zero_of_mem_segment hy he hz)).iteratedFDeriv_right
      (m := 1) (i := 2) (by norm_num)).differentiableAt (by norm_num))
    (fun z hz => by
      have hn := norm_ge_of_mem_segment he hz
      rw [norm_fderiv_iteratedFDeriv]
      calc _ ≤ C * (‖z‖ ^ 4)⁻¹ := (hC _ (ne_zero_of_mem_segment hy he hz)).2.2
        _ ≤ C * (2 ^ 4 * (‖y‖ ^ 4)⁻¹) := by gcongr; exact inv_pow_half_le hy hn 4
        _ = 16 * C * (‖y‖ ^ 4)⁻¹ := by ring)
    (left_mem_segment ℝ y (y + e)) (right_mem_segment ℝ y (y + e))
  simpa only [add_sub_cancel_left] using h

/-- First remainder: `‖(DK(Y) − DK(y)) a‖ ≤ 8C ‖y‖⁻³ ‖e‖ ‖a‖`. -/
theorem cancel1_le {y e : Pos d} (hy : y ≠ 0) (he : ‖e‖ ≤ ‖y‖ / 2) (a : Pos d) :
    ‖(fderiv ℝ (rieszForce (d := d) 0) (y + e) - fderiv ℝ (rieszForce (d := d) 0) y) a‖ ≤
      8 * C * (‖y‖ ^ 3)⁻¹ * ‖e‖ * ‖a‖ :=
  (ContinuousLinearMap.le_opNorm _ a).trans (by gcongr; exact dK_sub_le hC0 hC hy he)

/-- Second remainder (`a = ∂y`, `a₂ = ∂²y`, `b = ∂e`). -/
theorem cancel2_le {y e : Pos d} (hy : y ≠ 0) (he : ‖e‖ ≤ ‖y‖ / 2) (a a₂ b : Pos d) :
    ‖(fderiv ℝ (rieszForce (d := d) 0) (y + e) - fderiv ℝ (rieszForce (d := d) 0) y) a₂ +
        (iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) (y + e) ![a, a] -
          iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y ![a, a]) +
        (2 : ℝ) • iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) (y + e) ![a, b] +
        iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) (y + e) ![b, b]‖ ≤
      8 * C * (‖y‖ ^ 3)⁻¹ * ‖e‖ * ‖a₂‖ + 16 * C * (‖y‖ ^ 4)⁻¹ * ‖e‖ * ‖a‖ ^ 2 +
        16 * C * (‖y‖ ^ 3)⁻¹ * ‖a‖ * ‖b‖ + 8 * C * (‖y‖ ^ 3)⁻¹ * ‖b‖ ^ 2 := by
  set D2 := iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) with hD2
  have t1 := cancel1_le hC0 hC hy he a₂
  have t2 : ‖D2 (y + e) ![a, a] - D2 y ![a, a]‖ ≤ 16 * C * (‖y‖ ^ 4)⁻¹ * ‖e‖ * ‖a‖ ^ 2 := by
    have hsub : D2 (y + e) ![a, a] - D2 y ![a, a] = (D2 (y + e) - D2 y) ![a, a] := rfl
    rw [hsub]
    have h := (D2 (y + e) - D2 y).le_opNorm ![a, a]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    calc _ ≤ ‖D2 (y + e) - D2 y‖ * (‖a‖ * ‖a‖) := h
      _ ≤ 16 * C * (‖y‖ ^ 4)⁻¹ * ‖e‖ * (‖a‖ * ‖a‖) := by gcongr; exact d2K_sub_le hC0 hC hy he
      _ = _ := by ring
  have hn3 := d2K_near_le hC0 hC hy he
  have t3 : ‖(2 : ℝ) • D2 (y + e) ![a, b]‖ ≤ 16 * C * (‖y‖ ^ 3)⁻¹ * ‖a‖ * ‖b‖ := by
    rw [norm_smul, Real.norm_two]
    calc 2 * ‖D2 (y + e) ![a, b]‖ ≤ 2 * (‖D2 (y + e)‖ * ‖a‖ * ‖b‖) := by
          gcongr; exact norm_iteratedFDeriv_two_apply_le _ _ a b
      _ ≤ 2 * (8 * C * (‖y‖ ^ 3)⁻¹ * ‖a‖ * ‖b‖) := by gcongr
      _ = _ := by ring
  have t4 : ‖D2 (y + e) ![b, b]‖ ≤ 8 * C * (‖y‖ ^ 3)⁻¹ * ‖b‖ ^ 2 := by
    calc _ ≤ ‖D2 (y + e)‖ * ‖b‖ * ‖b‖ := norm_iteratedFDeriv_two_apply_le _ _ b b
      _ ≤ 8 * C * (‖y‖ ^ 3)⁻¹ * ‖b‖ * ‖b‖ := by gcongr
      _ = _ := by ring
  calc _ ≤ ‖(fderiv ℝ (rieszForce (d := d) 0) (y + e) - fderiv ℝ (rieszForce (d := d) 0) y) a₂‖ +
        ‖D2 (y + e) ![a, a] - D2 y ![a, a]‖ + ‖(2 : ℝ) • D2 (y + e) ![a, b]‖ +
        ‖D2 (y + e) ![b, b]‖ := norm_add₄_le
    _ ≤ _ := by gcongr

/-- First remainder in source form (eq:logcrude `‖a‖ ≤ c N² ‖y‖`): `≤ 8Cc N² ‖y‖⁻² ‖e‖`. -/
theorem cancel1_logcrude_le {y e a : Pos d} (hy : y ≠ 0) (he : ‖e‖ ≤ ‖y‖ / 2) {c N : ℝ}
    (ha : ‖a‖ ≤ c * N ^ 2 * ‖y‖) :
    ‖(fderiv ℝ (rieszForce (d := d) 0) (y + e) - fderiv ℝ (rieszForce (d := d) 0) y) a‖ ≤
      8 * C * c * N ^ 2 * (‖y‖ ^ 2)⁻¹ * ‖e‖ := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  calc _ ≤ 8 * C * (‖y‖ ^ 3)⁻¹ * ‖e‖ * ‖a‖ := cancel1_le hC0 hC hy he a
    _ ≤ 8 * C * (‖y‖ ^ 3)⁻¹ * ‖e‖ * (c * N ^ 2 * ‖y‖) := by gcongr
    _ = 8 * C * c * N ^ 2 * (‖y‖ ^ 2)⁻¹ * ‖e‖ := by field_simp

/-- Second remainder in source form: with `‖∂y‖, ‖∂²y‖ ≤ c N² ‖y‖` and `1 ≤ N`,
`≤ C' ‖y‖⁻² (N⁴ ‖e‖ + N² ‖∂e‖ + ‖∂e‖²/‖y‖)`, `C' = 8C(c + 2c² + 2c + 1)`. -/
theorem cancel2_logcrude_le {y e a a₂ b : Pos d} (hy : y ≠ 0) (he : ‖e‖ ≤ ‖y‖ / 2) {c N : ℝ}
    (hc : 0 ≤ c) (hN : 1 ≤ N) (ha : ‖a‖ ≤ c * N ^ 2 * ‖y‖) (ha₂ : ‖a₂‖ ≤ c * N ^ 2 * ‖y‖) :
    ‖(fderiv ℝ (rieszForce (d := d) 0) (y + e) - fderiv ℝ (rieszForce (d := d) 0) y) a₂ +
        (iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) (y + e) ![a, a] -
          iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) y ![a, a]) +
        (2 : ℝ) • iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) (y + e) ![a, b] +
        iteratedFDeriv ℝ 2 (rieszForce (d := d) 0) (y + e) ![b, b]‖ ≤
      8 * C * (c + 2 * c ^ 2 + 2 * c + 1) * (‖y‖ ^ 2)⁻¹ *
        (N ^ 4 * ‖e‖ + N ^ 2 * ‖b‖ + ‖b‖ ^ 2 / ‖y‖) := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hN2 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
  have hee := norm_nonneg e
  have hbb := norm_nonneg b
  refine (cancel2_le hC0 hC hy he a a₂ b).trans ?_
  have hA : 0 ≤ 8 * C * (‖y‖ ^ 2)⁻¹ := by positivity
  have e1 : 8 * C * (‖y‖ ^ 3)⁻¹ * ‖e‖ * ‖a₂‖ ≤ c * (8 * C * (‖y‖ ^ 2)⁻¹) * (N ^ 4 * ‖e‖) := by
    calc _ ≤ 8 * C * (‖y‖ ^ 3)⁻¹ * ‖e‖ * (c * N ^ 2 * ‖y‖) := by gcongr
      _ = c * (8 * C * (‖y‖ ^ 2)⁻¹) * (N ^ 2 * ‖e‖) := by field_simp
      _ ≤ _ := by gcongr
  have e2 : 16 * C * (‖y‖ ^ 4)⁻¹ * ‖e‖ * ‖a‖ ^ 2 ≤
      (2 * c ^ 2) * (8 * C * (‖y‖ ^ 2)⁻¹) * (N ^ 4 * ‖e‖) := by
    calc _ ≤ 16 * C * (‖y‖ ^ 4)⁻¹ * ‖e‖ * (c * N ^ 2 * ‖y‖) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have e3 : 16 * C * (‖y‖ ^ 3)⁻¹ * ‖a‖ * ‖b‖ ≤ (2 * c) * (8 * C * (‖y‖ ^ 2)⁻¹) * (N ^ 2 * ‖b‖) := by
    calc _ ≤ 16 * C * (‖y‖ ^ 3)⁻¹ * (c * N ^ 2 * ‖y‖) * ‖b‖ := by gcongr
      _ = _ := by field_simp; ring
  have e4 : 8 * C * (‖y‖ ^ 3)⁻¹ * ‖b‖ ^ 2 = 1 * (8 * C * (‖y‖ ^ 2)⁻¹) * (‖b‖ ^ 2 / ‖y‖) := by
    field_simp
  have hX : 0 ≤ N ^ 4 * ‖e‖ := by positivity
  have hY : 0 ≤ N ^ 2 * ‖b‖ := by positivity
  have hZ : 0 ≤ ‖b‖ ^ 2 / ‖y‖ := by positivity
  set A := 8 * C * (‖y‖ ^ 2)⁻¹ with hAdef
  have hfin : c * A * (N ^ 4 * ‖e‖) + (2 * c ^ 2) * A * (N ^ 4 * ‖e‖) + (2 * c) * A * (N ^ 2 * ‖b‖) +
      1 * A * (‖b‖ ^ 2 / ‖y‖) ≤
      8 * C * (c + 2 * c ^ 2 + 2 * c + 1) * (‖y‖ ^ 2)⁻¹ * (N ^ 4 * ‖e‖ + N ^ 2 * ‖b‖ + ‖b‖ ^ 2 / ‖y‖) := by
    have hAc : 8 * C * (c + 2 * c ^ 2 + 2 * c + 1) * (‖y‖ ^ 2)⁻¹ = (c + 2 * c ^ 2 + 2 * c + 1) * A := by
      rw [hAdef]; ring
    rw [hAc]
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    have k1 : 0 ≤ c * A * (N ^ 2 * ‖b‖ + ‖b‖ ^ 2 / ‖y‖) := by positivity
    have k2 : 0 ≤ 2 * c ^ 2 * A * (N ^ 2 * ‖b‖ + ‖b‖ ^ 2 / ‖y‖) := by positivity
    have k3 : 0 ≤ 2 * c * A * (N ^ 4 * ‖e‖ + ‖b‖ ^ 2 / ‖y‖) := by positivity
    have k4 : 0 ≤ 1 * A * (N ^ 4 * ‖e‖ + N ^ 2 * ‖b‖) := by positivity
    nlinarith [k1, k2, k3, k4]
  linarith [e1, e2, e3, e4, hfin]

end Bounds

end KineticRiesz.Impl.LaneG.FailEnt
