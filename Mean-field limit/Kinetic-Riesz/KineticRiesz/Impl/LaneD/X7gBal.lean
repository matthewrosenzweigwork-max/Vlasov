module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# X7g node GP.4d, balancing (source l.8847-8856)

"Adding and balancing give `C(Δ D_W R^{d-1-s} + W^{-3} R^{-s}) ≤ C (Δ D_W)^σ W^{-3+3σ}`, `σ = s/(d-1)`,
where `R = (Δ D_W W^3)^{-1/(d-1)}`." With `X = Δ D_W` the two terms are equal, so the sum is exactly
`2 X^σ W^{-3+3σ}`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

/-- **GP.4d (balancing).** -/
theorem globalP_balance {d : ℕ} (hd : 2 ≤ d) {s X W : ℝ} (hX : 0 < X) (hW : 0 < W) :
    X * ((X * W ^ (3 : ℝ)) ^ (-1 / ((d : ℝ) - 1))) ^ ((d : ℝ) - 1 - s) +
        W ^ (-3 : ℝ) * ((X * W ^ (3 : ℝ)) ^ (-1 / ((d : ℝ) - 1))) ^ (-s) =
      2 * X ^ (s / ((d : ℝ) - 1)) * W ^ (-3 + 3 * (s / ((d : ℝ) - 1))) := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD1 : (d : ℝ) - 1 ≠ 0 := by linarith
  set D1 : ℝ := (d : ℝ) - 1 with hD1def
  set σ : ℝ := s / D1 with hσ
  have hW3 : 0 < W ^ (3 : ℝ) := Real.rpow_pos_of_pos hW _
  set Y : ℝ := X * W ^ (3 : ℝ) with hY
  have hY0 : 0 < Y := mul_pos hX hW3
  have hR1 : (Y ^ (-1 / D1)) ^ (D1 - s) = Y ^ (-1 : ℝ) * Y ^ σ := by
    rw [← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
    congr 1
    rw [hσ]; field_simp; ring
  have hR2 : (Y ^ (-1 / D1)) ^ (-s) = Y ^ σ := by
    rw [← Real.rpow_mul hY0.le]
    congr 1
    rw [hσ]; field_simp
  have hYσ : Y ^ σ = X ^ σ * W ^ (3 * σ) := by
    rw [hY, Real.mul_rpow hX.le hW3.le, ← Real.rpow_mul hW.le]
  have hYm : Y ^ (-1 : ℝ) = X⁻¹ * W ^ (-3 : ℝ) := by
    rw [Real.rpow_neg_one, hY, mul_inv, Real.rpow_neg hW.le]
  have hWW : W ^ (-3 : ℝ) * W ^ (3 * σ) = W ^ (-3 + 3 * σ) := by
    rw [← Real.rpow_add hW]
  rw [hR1, hR2, hYσ, hYm]
  have hXX : X * X⁻¹ = 1 := mul_inv_cancel₀ hX.ne'
  calc X * (X⁻¹ * W ^ (-3 : ℝ) * (X ^ σ * W ^ (3 * σ))) + W ^ (-3 : ℝ) * (X ^ σ * W ^ (3 * σ))
      = 2 * X ^ σ * (W ^ (-3 : ℝ) * W ^ (3 * σ)) := by
        linear_combination (W ^ (-3 : ℝ) * (X ^ σ * W ^ (3 * σ))) * hXX
    _ = 2 * X ^ σ * W ^ (-3 + 3 * σ) := by rw [hWW]

end KineticRiesz.Impl.LaneD.X7g
