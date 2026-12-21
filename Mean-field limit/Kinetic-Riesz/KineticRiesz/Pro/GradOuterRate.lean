module
public import KineticRiesz.Pro.GradOuterMoment

/-! # Rates in the second-range conditional mean
In the centered term the time-scale power in the denominator cancels.
Keep the rate constant independent of all integration, size and scale variables.
-/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.PropGradientAux
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
  {a₀ : Phase d → ℝ} {C₀ : ℝ} {ψ : ℝ → ℝ} {χ : Pos d → ℝ}

variable {D L J A e B H r ρ : ℝ} {N : ℕ}

theorem qasm_product_rate (hD : 0 ≤ D) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hA : 0 ≤ A)
    (hB : 0 ≤ B) {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    (D*X)^2 * (3*((A*Z)*(L*B))^2) + (D^2*J*X*Z*Y)^2 ≤
      ((2*D*A*L + D^2*J)*X*Z*(B+Y))^2 := by
  let p := D*A*L*X*Z*B
  let q := D^2*J*X*Z*Y
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have he : (D*X)^2 * (3*((A*Z)*(L*B))^2) = 3*p^2 := by unfold p; ring
  rw [he]
  refine le_trans (b := (2*p+q)^2) ?_ (pow_le_pow_left₀ (by positivity) ?_ 2)
  · change 3*p^2 + q^2 ≤ _
    nlinarith [mul_nonneg hp hq]
  · unfold p q
    linarith [show 0 ≤ 2*D*A*L*X*Z*Y by positivity,
      show 0 ≤ D^2*J*X*Z*B by positivity]

theorem qasm_fixed_rate (hD : 0 ≤ D) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hr : 0 < r) (hH : 0 < H) (hn : 0 < (N:ℝ)) (ρ e : ℝ) :
    (D*r^(ρ-1))^2 * (3*((A*((N:ℝ)^(-(1/2:ℝ))*H^(-e)))*(L*B))^2) +
      D^2*((J*(D*r^ρ))^2/N) ≤
      ((2*D*A*L + D^2*J)*r^(ρ-1)*((N:ℝ)^(-(1/2:ℝ))*H^(-e))*(B+r*H^e))^2 := by
  have h1 : ((N:ℝ)^(-(1/2:ℝ)))^2 = (N:ℝ)⁻¹ := by
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
    rw [Real.rpow_neg hn.le,Real.rpow_one]
  have h2 : H^(-e) * H^e = 1 := by rw [← Real.rpow_add hH,neg_add_cancel,Real.rpow_zero]
  have h3 : r^(ρ-1) * r = r^ρ := by rw [← Real.rpow_add_one hr.ne',sub_add_cancel]
  have h4 : D^2*((J*(D*r^ρ))^2/N) =
      (D^2*J*r^(ρ-1)*((N:ℝ)^(-(1/2:ℝ))*H^(-e))*(r*H^e))^2 := by
    rw [show D^2*J*r^(ρ-1)*((N:ℝ)^(-(1/2:ℝ))*H^(-e))*(r*H^e) =
        D^2*J*(r^(ρ-1)*r)*(H^(-e)*H^e)*(N:ℝ)^(-(1/2:ℝ)) by ring,
      h3,h2,mul_pow _ ((N:ℝ)^(-(1/2:ℝ))),h1,div_eq_mul_inv]
    ring
  rw [h4]
  exact qasm_product_rate hD hL hJ hA hB (by positivity) (by positivity) (by positivity)
#print axioms qasm_fixed_rate
end KineticRiesz.Impl.LaneC.PropGradientAux
