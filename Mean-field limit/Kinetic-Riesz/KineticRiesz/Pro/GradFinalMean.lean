module
public import KineticRiesz.Pro.GradFinalBad

/-!
# Absorption at the scale of the conditional-mean bound

The factor N⁴, the normalization N−1, the derivative of the force, and
the factor of the bad-event probability are all retained. This estimate
compares the right hand side of the G8 bound with the target scale.
It does not assert the G8 bound on the conditional mean. See lines
2728–2744.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal

variable {d N : ℕ}
  {K : Pos d → Pos d} {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {s CK Ca : ℝ} {w f₀ a₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


theorem qasm_count {N : ℝ} (hN : 2 ≤ N) (x : ℝ) :
    N^4 * ((N - 1)⁻¹ * x)^2 ≤ 4 * N^2 * x^2 := by
  have h0 : 0 < N - 1 := by linarith
  have hb : N^2 * (N-1)⁻¹ ≤ 2*N := by
    rw [← div_eq_mul_inv,div_le_iff₀ h0]
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ N^2 * (N-1)⁻¹) hb 2
  convert mul_le_mul_of_nonneg_right h2 (sq_nonneg x) using 1 <;> ring

theorem qasm_mean_exception {e r s b P L X : ℝ} (hN : (2:ℝ) ≤ N) (hr : 0 < r) (hr1 : r ≤ 1)
    (hα : 1 + s ≤ alpha d e) (hP : 0 ≤ P)
    (hbad : (L * b⁻¹ * (r^d)⁻¹)^2 * ((N:ℝ) * P) ≤ X) (h Cq : ℝ) :
    (N : ℝ)^4 * ((h / ((N : ℝ) - 1) * (h * (Cq * b⁻¹ * (r^(-(1 + s + 1)) * L))))^2 * P) ≤
      4 * Cq^2 * (Acal d e N r * h^2 / r)^2 * (X / N) := by
  have hN0 : (0:ℝ) < N := by linarith
  have hpow : r^(-(1 + s + 1)) ≤ r^(rho d e - 1) * (r^d)⁻¹ := by
    rw [← Real.rpow_natCast r,← Real.rpow_neg hr.le,← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by unfold rho; linarith)
  have hpow' := pow_le_pow_left₀ (Real.rpow_nonneg hr.le _) hpow 2
  let z := (N : ℝ) - 1
  have h1 := mul_le_mul_of_nonneg_right (qasm_count hN (h^2 * Cq * b⁻¹ * L * r^(-(1+s+1)))) hP
  have h2 := mul_le_mul_of_nonneg_left hpow'
    (show 0 ≤ 4 * (N:ℝ)^2 * (h^2 * Cq * b⁻¹ * L)^2 * P by positivity)
  have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbad hN0.le)
    (show 0 ≤ 4 * Cq^2 * (Acal d e N r * h^2 / r)^2 by positivity)
  refine le_trans (le_trans (le_of_eq ?_) h1) (le_trans (le_trans (le_of_eq ?_) h2)
    (le_trans (le_of_eq ?_) h3))
  · simp only [div_eq_mul_inv]
    ring
  · ring
  · rw [Real.rpow_sub_one hr.ne']
    unfold Acal
    field_simp

theorem qasm_mean_absorb {e s c κ r b H M r₀ δ CA P Cg : ℝ}
    (he : 0 < e) (hs : 0 ≤ s) (hα : 1 + s ≤ alpha d e)
    (hκ : 0 < κ) (hreg : ShiftRegime d e κ 1 r₀ δ N H M)
    (hr : 0 < r) (hr1 : r ≤ 1) (hrc : (N : ℝ)^(-c) ≤ r) (hbl : r ^ beta e ≤ b)
    (hCA : 0 ≤ CA) (hP : 0 ≤ P) (hPg : P ≤ Cg * (N : ℝ)^(-(qasmPower d e c + 1))) (hg : 0 ≤ Cg)
    (h C Cq J : ℝ) :
    let Z := (N : ℝ)^(-(1/2 : ℝ)) * H^(-e)
    let D := Acal d e N r * h^2 * Z / r
    (N : ℝ)^4 * ((C * ((N : ℝ) - 1)⁻¹ * h^2 * r^(rho d e - 1) * Z * J)^2 +
      (h / ((N : ℝ) - 1) * (h * (Cq * b⁻¹ * (r^(-(1 + s + 1)) *
        afieldBndU CA 1 δ H M (alpha d e) N))))^2 * P) ≤
      4 * C^2 * (D * J)^2 + 4 * Cq^2 * qasmA CA^2 * Cg * D^2 * (1 / N) := by
  intro Z D
  have hN := hreg.1
  have hN0 : (0 : ℝ) < N := by linarith
  have hPN : (N : ℝ) * P ≤ Cg * (N : ℝ)^(-qasmPower d e c) := by
    refine (mul_le_mul_of_nonneg_left hPg hN0.le).trans_eq ?_
    rw [mul_left_comm, mul_comm (N:ℝ), ← Real.rpow_add_one hN0.ne']
    congr 2
    ring
  have hb := qasm_bad he (by linarith : 0 ≤ alpha d e) hκ hreg hr hrc hbl hCA
    (mul_nonneg hN0.le hP) hPN hg
  rw [mul_add]
  apply add_le_add
  · have key := qasm_count hN (C * h^2 * r^(rho d e - 1) * Z * J)
    unfold D Acal
    rw [Real.rpow_sub_one hr.ne'] at key ⊢
    convert key using 1 <;> ring
  · refine (qasm_mean_exception hN hr hr1 hα hP hb h Cq).trans_eq ?_
    unfold D Z
    ring

#print axioms qasm_mean_absorb
end KineticRiesz.Impl.LaneC.PropGradientAux
end
