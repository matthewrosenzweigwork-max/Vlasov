module

public import KineticRiesz.Impl.LaneC.PairFlow
public import KineticRiesz.Frozen.LaneC.Sec2.Kr
public import KineticRiesz.Frozen.LaneC.Sec2.PairG

/-!
# lem:pair: pointwise bounds on `K_r` and the pair integrand `G_u` (eq:G, l.1288-1291)
-/

set_option autoImplicit false

public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal ContDiff

namespace KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ}

/-- `|K_r(y)| ≤ C_K 2^{1+s} r^{-(1+s)} 1_{|y| ≤ 2r}` for `0 < r ≤ 1/2` (l.1172-1174, eq:K). -/
theorem Kr_norm_le (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ} {s CK r : ℝ} (hs : 0 ≤ s)
    (hK : KernelBounds s CK K) (hχ : IsRadialCutoff χ) (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (y : Pos d) :
    ‖Kr K χ r y‖ ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s)) *
      (closedBall (0 : Pos d) (2 * r)).indicator 1 y := by
  have hK0 := hK 0 (Nat.zero_le _)
  simp only [norm_iteratedFDeriv_zero, CharP.cast_eq_zero, add_zero] at hK0
  have hCK : 0 ≤ CK := by
    let e : Pos d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    exact (norm_nonneg _).trans (hK0.2 e he.ge)
  have hpos : 0 ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s)) := by positivity
  unfold Kr
  split_ifs with hy0
  · rw [norm_zero]
    exact mul_nonneg hpos (indicator_nonneg (fun _ _ => zero_le_one) _)
  · have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
    by_cases hy2 : ‖y‖ ≤ 2 * r
    · rw [indicator_of_mem (by simpa [mem_closedBall, dist_zero_right] using hy2), Pi.one_apply,
        mul_one, norm_smul]
      by_cases hyr : ‖y‖ < r / 2
      · have h1 : χ (r⁻¹ • y) = 1 := hχ.2.2.2.1 _ (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_lt_iff₀ hr]
          linarith)
        have h2 : χ ((2 / r) • y) = 1 := hχ.2.2.2.1 _ (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
            div_lt_one hr]
          linarith)
        rw [h1, h2, sub_self, norm_zero, zero_mul]; exact hpos
      · push_neg at hyr
        have hc1 := radialCutoff_mem_Icc hχ (r⁻¹ • y)
        have hc2 := radialCutoff_mem_Icc hχ ((2 / r) • y)
        have hcoef : ‖χ (r⁻¹ • y) - χ ((2 / r) • y)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hc1.1, hc1.2, hc2.1, hc2.2]
        have hr2 : 0 < r / 2 := by linarith
        have hKy : ‖K y‖ ≤ CK * 2 ^ (1 + s) * r ^ (-(1 + s)) := by
          have hpow : (r / 2) ^ (-(1 + s)) = 2 ^ (1 + s) * r ^ (-(1 + s)) := by
            rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
              div_eq_mul_inv, inv_inv, mul_comm]
          have hge1 : 1 ≤ (r / 2) ^ (-(1 + s)) :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr2 (by linarith) (by linarith)
          by_cases hy1 : ‖y‖ ≤ 1
          · refine (hK0.1 y hyp hy1).trans ?_
            rw [mul_assoc, ← hpow]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hr2 hyr (by linarith)) hCK
          · push_neg at hy1
            refine (hK0.2 y hy1.le).trans ?_
            rw [mul_assoc, ← hpow]
            exact le_mul_of_one_le_right hCK hge1
        calc ‖χ (r⁻¹ • y) - χ ((2 / r) • y)‖ * ‖K y‖ ≤ 1 * ‖K y‖ :=
              mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact hKy
    · push_neg at hy2
      have h1 : χ (r⁻¹ • y) = 0 := hχ.2.2.2.2 _ (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), lt_inv_mul_iff₀ hr]
        linarith)
      have h2 : χ ((2 / r) • y) = 0 := hχ.2.2.2.2 _ (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
          lt_div_iff₀ hr]
        linarith)
      rw [h1, h2, sub_self, zero_smul, norm_zero]
      exact mul_nonneg hpos (indicator_nonneg (fun _ _ => zero_le_one) _)

/-- `|G_u(z₁,z₂)| ≤ |K_r(x₁ - x₂)| |ℓ[b](z₁)|` (eq:G; the velocity cutoff factor lies in `[0,1]`). -/
theorem pairG_abs_le {K : Pos d → Pos d} {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) (ψ : ℝ → ℝ)
    (r b lam : ℝ) (cutoff : Bool) (g a : Phase d → ℝ) (z₁ z₂ : Phase d) :
    |pairG K χ ψ r b lam cutoff g a z₁ z₂| ≤
      ‖Kr K χ r (z₁.1 - z₂.1)‖ * ‖ψ (a z₁ / b) • velScore g z₁‖ := by
  unfold pairG
  rw [abs_mul]
  have hc : |(if cutoff then 1 - χ ((lam * (a z₁ + b)⁻¹)⁻¹ • (z₁.2 - z₂.2)) else 1)| ≤ 1 := by
    split_ifs
    · have := radialCutoff_mem_Icc hχ ((lam * (a z₁ + b)⁻¹)⁻¹ • (z₁.2 - z₂.2))
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    · simp
  calc _ ≤ ‖Kr K χ r (z₁.1 - z₂.1)‖ * ‖ψ (a z₁ / b) • velScore g z₁‖ * 1 :=
        mul_le_mul (abs_real_inner_le_norm _ _) hc (abs_nonneg _) (by positivity)
    _ = _ := mul_one _

end KineticRiesz.Impl.LaneC.LemPairAux
