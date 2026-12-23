module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# LE-19 arithmetic (lane J, helper H1 for lem:est, author lane A): the real-number steps of `le19_of_17bScore`

Pure real arithmetic, no phase-space content. With `ℓ = log n ≥ 0`, `a = (d - q)/2 + orbitExcess`, `b ∈ (0, 1/2]`,
`L = √b`:
* `abs_arith`, `der_arith`: absorb the `Gχ`, `G1` score bounds (`c (2 H ℓ)²`, `c ((2Hℓ)² + (2Hℓ)³)`) and the
  indicator-plus-density factor of the 17a-chi and 17b bounds into `A (1 + ℓ)³ b^{-a}` (resp. times `1 + u/b`).
* `avg_main`, `grad_main`: integrate over `u ∈ (0, √b]` (`√b · b^{-a} = b^{1/2 - a}` and `√b (1 + √b/b) ≤ 2`) and absorb
  the constants into the frozen form `C (1 + ℓ)^C b^{..}` with a real exponent `C ≥ 3`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneJ.LemEst.Le19Arith

theorem l2_le_cube {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : ℓ ^ 2 ≤ (1 + ℓ) ^ 3 := by
  nlinarith [pow_nonneg hℓ 3, sq_nonneg ℓ]

theorem l3_le_cube {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : ℓ ^ 3 ≤ (1 + ℓ) ^ 3 := by
  nlinarith [pow_nonneg hℓ 3, sq_nonneg ℓ, pow_nonneg hℓ 2]

/-- The 17a-chi bound at the transported phases, absorbed into `A (1 + ℓ)³ b^{-a}`. -/
theorem abs_arith {C0 cχ H W Mb b ℓ a P ind : ℝ} (hC0 : 0 ≤ C0) (hcχ : 0 ≤ cχ) (hW : 0 ≤ W)
    (hMb : 0 ≤ Mb) (hb : 0 < b) (hb1 : b ≤ 1) (hP : 0 ≤ P) (hℓ : 0 ≤ ℓ) (hind : ind ≤ 1) :
    C0 * (cχ * (2 * (H * ℓ)) ^ 2) * W * b ^ (-a) * (ind + Mb * b ^ P) ≤
      (C0 * cχ * (2 * H) ^ 2 * W * (1 + Mb)) * (1 + ℓ) ^ 3 * b ^ (-a) := by
  have hbP : b ^ P ≤ 1 := Real.rpow_le_one hb.le hb1 hP
  have h1 : (2 * (H * ℓ)) ^ 2 ≤ (2 * H) ^ 2 * (1 + ℓ) ^ 3 := by
    calc (2 * (H * ℓ)) ^ 2 = (2 * H) ^ 2 * ℓ ^ 2 := by ring
      _ ≤ (2 * H) ^ 2 * (1 + ℓ) ^ 3 := mul_le_mul_of_nonneg_left (l2_le_cube hℓ) (sq_nonneg _)
  have h2 : ind + Mb * b ^ P ≤ 1 + Mb := by
    nlinarith [mul_le_mul_of_nonneg_left hbP hMb]
  have hX0 : 0 ≤ C0 * (cχ * (2 * (H * ℓ)) ^ 2) * W * b ^ (-a) := by positivity
  calc C0 * (cχ * (2 * (H * ℓ)) ^ 2) * W * b ^ (-a) * (ind + Mb * b ^ P)
      ≤ C0 * (cχ * (2 * (H * ℓ)) ^ 2) * W * b ^ (-a) * (1 + Mb) :=
        mul_le_mul_of_nonneg_left h2 hX0
    _ ≤ C0 * (cχ * ((2 * H) ^ 2 * (1 + ℓ) ^ 3)) * W * b ^ (-a) * (1 + Mb) := by gcongr
    _ = (C0 * cχ * (2 * H) ^ 2 * W * (1 + Mb)) * (1 + ℓ) ^ 3 * b ^ (-a) := by ring

/-- The 17b derivative bound, absorbed into `A (1 + ℓ)³ b^{-a} (1 + u/b)`. -/
theorem der_arith {C1 cχ cG H W Mb Cx Cv b ℓ a P u ind : ℝ} (hC1 : 0 ≤ C1) (hcχ : 0 ≤ cχ) (hcG : 0 ≤ cG)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hMb : 0 ≤ Mb) (hCx : 0 ≤ Cx) (hCv : 0 ≤ Cv) (hb : 0 < b) (hb1 : b ≤ 1)
    (hP : 0 ≤ P) (hℓ : 0 ≤ ℓ) (hu : 0 ≤ u) (hind : ind ≤ 1) :
    C1 * W * b ^ (-a) * (1 + u / b) * (ind + Mb * b ^ P) *
        ((cχ * (2 * (H * ℓ)) ^ 2) * (1 + Cx) + (cG * ((2 * (H * ℓ)) ^ 2 + (2 * (H * ℓ)) ^ 3)) * Cv) ≤
      (C1 * W * (1 + Mb) *
        (cχ * (2 * H) ^ 2 * (1 + Cx) + cG * ((2 * H) ^ 2 + (2 * H) ^ 3) * Cv)) *
        (1 + ℓ) ^ 3 * b ^ (-a) * (1 + u / b) := by
  have hbP : b ^ P ≤ 1 := Real.rpow_le_one hb.le hb1 hP
  have h2 : ind + Mb * b ^ P ≤ 1 + Mb := by
    nlinarith [mul_le_mul_of_nonneg_left hbP hMb]
  have hH2 : 0 ≤ 2 * H := by positivity
  have h1 : (2 * (H * ℓ)) ^ 2 ≤ (2 * H) ^ 2 * (1 + ℓ) ^ 3 := by
    calc (2 * (H * ℓ)) ^ 2 = (2 * H) ^ 2 * ℓ ^ 2 := by ring
      _ ≤ (2 * H) ^ 2 * (1 + ℓ) ^ 3 := mul_le_mul_of_nonneg_left (l2_le_cube hℓ) (sq_nonneg _)
  have h3 : (2 * (H * ℓ)) ^ 3 ≤ (2 * H) ^ 3 * (1 + ℓ) ^ 3 := by
    calc (2 * (H * ℓ)) ^ 3 = (2 * H) ^ 3 * ℓ ^ 3 := by ring
      _ ≤ (2 * H) ^ 3 * (1 + ℓ) ^ 3 := mul_le_mul_of_nonneg_left (l3_le_cube hℓ) (pow_nonneg hH2 3)
  have e1 : (cχ * (2 * (H * ℓ)) ^ 2) * (1 + Cx) ≤ cχ * (2 * H) ^ 2 * (1 + Cx) * (1 + ℓ) ^ 3 := by
    calc (cχ * (2 * (H * ℓ)) ^ 2) * (1 + Cx) ≤ (cχ * ((2 * H) ^ 2 * (1 + ℓ) ^ 3)) * (1 + Cx) := by gcongr
      _ = cχ * (2 * H) ^ 2 * (1 + Cx) * (1 + ℓ) ^ 3 := by ring
  have e2 : (cG * ((2 * (H * ℓ)) ^ 2 + (2 * (H * ℓ)) ^ 3)) * Cv ≤
      cG * ((2 * H) ^ 2 + (2 * H) ^ 3) * Cv * (1 + ℓ) ^ 3 := by
    have hs : (2 * (H * ℓ)) ^ 2 + (2 * (H * ℓ)) ^ 3 ≤ ((2 * H) ^ 2 + (2 * H) ^ 3) * (1 + ℓ) ^ 3 := by
      nlinarith [h1, h3]
    calc (cG * ((2 * (H * ℓ)) ^ 2 + (2 * (H * ℓ)) ^ 3)) * Cv
        ≤ (cG * (((2 * H) ^ 2 + (2 * H) ^ 3) * (1 + ℓ) ^ 3)) * Cv :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hcG) hCv
      _ = cG * ((2 * H) ^ 2 + (2 * H) ^ 3) * Cv * (1 + ℓ) ^ 3 := by ring
  have hG : (cχ * (2 * (H * ℓ)) ^ 2) * (1 + Cx) + (cG * ((2 * (H * ℓ)) ^ 2 + (2 * (H * ℓ)) ^ 3)) * Cv ≤
      (cχ * (2 * H) ^ 2 * (1 + Cx) + cG * ((2 * H) ^ 2 + (2 * H) ^ 3) * Cv) * (1 + ℓ) ^ 3 := by
    nlinarith [e1, e2]
  have hX0 : 0 ≤ C1 * W * b ^ (-a) * (1 + u / b) := by positivity
  have hG0 : 0 ≤ (cχ * (2 * (H * ℓ)) ^ 2) * (1 + Cx) + (cG * ((2 * (H * ℓ)) ^ 2 + (2 * (H * ℓ)) ^ 3)) * Cv := by
    positivity
  calc C1 * W * b ^ (-a) * (1 + u / b) * (ind + Mb * b ^ P) *
        ((cχ * (2 * (H * ℓ)) ^ 2) * (1 + Cx) + (cG * ((2 * (H * ℓ)) ^ 2 + (2 * (H * ℓ)) ^ 3)) * Cv)
      ≤ C1 * W * b ^ (-a) * (1 + u / b) * (1 + Mb) *
        ((cχ * (2 * (H * ℓ)) ^ 2) * (1 + Cx) + (cG * ((2 * (H * ℓ)) ^ 2 + (2 * (H * ℓ)) ^ 3)) * Cv) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hX0) hG0
    _ ≤ C1 * W * b ^ (-a) * (1 + u / b) * (1 + Mb) *
        ((cχ * (2 * H) ^ 2 * (1 + Cx) + cG * ((2 * H) ^ 2 + (2 * H) ^ 3) * Cv) * (1 + ℓ) ^ 3) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = (C1 * W * (1 + Mb) *
        (cχ * (2 * H) ^ 2 * (1 + Cx) + cG * ((2 * H) ^ 2 + (2 * H) ^ 3) * Cv)) *
        (1 + ℓ) ^ 3 * b ^ (-a) * (1 + u / b) := by ring

theorem sqrt_mul_rpow {b : ℝ} (a : ℝ) (hb : 0 < b) : Real.sqrt b * b ^ (-a) = b ^ (1 / 2 - a) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb]
  congr 1

theorem sqrt_arith {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) : Real.sqrt b * (1 + Real.sqrt b / b) ≤ 2 := by
  have hs : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
  have hs1 : Real.sqrt b ≤ 1 :=
    (Real.sqrt_le_sqrt (hb2.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans_eq Real.sqrt_one
  calc Real.sqrt b * (1 + Real.sqrt b / b) = Real.sqrt b + (Real.sqrt b * Real.sqrt b) / b := by ring
    _ = Real.sqrt b + 1 := by rw [hs, div_self hb.ne']
    _ ≤ 2 := by linarith

/-- `A (1 + ℓ)³ ≤ C (1 + ℓ)^C` (real exponent) once `A ≤ C` and `3 ≤ C`. -/
theorem absorb {A ℓ C : ℝ} (hA : 0 ≤ A) (hℓ : 0 ≤ ℓ) (hAC : A ≤ C) (hC : 3 ≤ C) :
    A * (1 + ℓ) ^ 3 ≤ C * (1 + ℓ) ^ C := by
  have h3 : (1 + ℓ) ^ (3 : ℕ) ≤ (1 + ℓ) ^ C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast hC)
  exact mul_le_mul hAC h3 (by positivity) (hA.trans hAC)

/-- The `avgU` half: `√b · A (1 + ℓ)³ b^{-a} ≤ C (1 + ℓ)^C b^{1/2 - a}`. -/
theorem avg_main {A ℓ b a C : ℝ} (hA : 0 ≤ A) (hℓ : 0 ≤ ℓ) (hb : 0 < b) (hAC : A ≤ C) (hC : 3 ≤ C) :
    Real.sqrt b * (A * (1 + ℓ) ^ 3 * b ^ (-a)) ≤ C * (1 + ℓ) ^ C * b ^ (1 / 2 - a) := by
  calc Real.sqrt b * (A * (1 + ℓ) ^ 3 * b ^ (-a)) = (A * (1 + ℓ) ^ 3) * (Real.sqrt b * b ^ (-a)) := by ring
    _ = (A * (1 + ℓ) ^ 3) * b ^ (1 / 2 - a) := by rw [sqrt_mul_rpow a hb]
    _ ≤ (C * (1 + ℓ) ^ C) * b ^ (1 / 2 - a) :=
        mul_le_mul_of_nonneg_right (absorb hA hℓ hAC hC) (Real.rpow_nonneg hb.le _)

/-- The `gradL` half: `A (1 + ℓ)³ b^{-a} (1 + √b/b) · √b ≤ C (1 + ℓ)^C b^{-a}`. -/
theorem grad_main {A ℓ b a C : ℝ} (hA : 0 ≤ A) (hℓ : 0 ≤ ℓ) (hb : 0 < b) (hb2 : b ≤ 1 / 2)
    (h2A : 2 * A ≤ C) (hC : 3 ≤ C) :
    A * (1 + ℓ) ^ 3 * b ^ (-a) * (1 + Real.sqrt b / b) * Real.sqrt b ≤ C * (1 + ℓ) ^ C * b ^ (-a) := by
  have hX0 : 0 ≤ A * (1 + ℓ) ^ 3 * b ^ (-a) := by positivity
  calc A * (1 + ℓ) ^ 3 * b ^ (-a) * (1 + Real.sqrt b / b) * Real.sqrt b
      = (A * (1 + ℓ) ^ 3 * b ^ (-a)) * (Real.sqrt b * (1 + Real.sqrt b / b)) := by ring
    _ ≤ (A * (1 + ℓ) ^ 3 * b ^ (-a)) * 2 := mul_le_mul_of_nonneg_left (sqrt_arith hb hb2) hX0
    _ = ((2 * A) * (1 + ℓ) ^ 3) * b ^ (-a) := by ring
    _ ≤ (C * (1 + ℓ) ^ C) * b ^ (-a) :=
        mul_le_mul_of_nonneg_right (absorb (by positivity) hℓ h2A hC) (Real.rpow_nonneg hb.le _)

end KineticRiesz.Impl.LaneJ.LemEst.Le19Arith
