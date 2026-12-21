module
public import KineticRiesz.Pro.GradFinalParams
public import KineticRiesz.Impl.LaneC.PropGradientInterQEndU
public import KineticRiesz.Impl.LaneC.ShiftsGood

/-!
# Absorbing the exceptional term for intersecting pairs

Factor out the same power of the short time h as in the main term.
The probability exponent is fixed by the table row and dimension alone.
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


def qasmA (CA : ℝ) := 2 * CA * (2 + 3 * (max (1:ℝ) 0 / Real.log 2 + 1))

def qasmPower (d : ℕ) (e c : ℝ) :=
  2 * ((2 + max (1:ℝ) 0 * (alpha d e + 2)) + c * beta e + c * d) + 1

theorem qasm_bad {e c κ r b H M r₀ δ CA P Cg : ℝ}
    (he : 0 < e) (hα : 0 ≤ alpha d e)
    (hκ : 0 < κ) (hreg : ShiftRegime d e κ 1 r₀ δ N H M)
    (hr : 0 < r) (hrc : (N : ℝ)^(-c) ≤ r) (hbl : r ^ beta e ≤ b)
    (hCA : 0 ≤ CA) (hP : 0 ≤ P) (hPg : P ≤ Cg * (N : ℝ)^(-qasmPower d e c)) (hg : 0 ≤ Cg) :
    (afieldBndU CA 1 δ H M (alpha d e) N * b⁻¹ * (r ^ d)⁻¹)^2 * P ≤
      (qasmA CA)^2 * Cg * ((N : ℝ)^(-(1/2 : ℝ)) * H^(-e))^2 := by
  obtain ⟨hN2,hM,hH,hMH,hH1,hδ,-⟩ := regime_basic hκ hreg
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA0 : 0 ≤ afieldBndU CA 1 δ H M (alpha d e) N := by unfold afieldBndU; positivity
  let p := 2 + max (1:ℝ) 0 * (alpha d e + 2)
  have hA : afieldBndU CA 1 δ H M (alpha d e) N ≤ qasmA CA * (N : ℝ)^p :=
    afield_expr_le hCA hN2 hM hreg.2.2.2.2.2.1 hMH hH1 hα hδ.le
  have hβ : 0 ≤ beta e := by unfold beta; linarith
  have hb : 0 < b := (Real.rpow_pos_of_pos hr _).trans_le hbl
  have hbi : b⁻¹ ≤ (N : ℝ)^(c * beta e) := by
    have ht := (Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) hrc hβ).trans hbl
    rw [← Real.rpow_mul hN0.le, neg_mul, Real.rpow_neg hN0.le] at ht
    exact (inv_le_inv₀ hb (by positivity : (0:ℝ) < ((N : ℝ) ^ (c * beta e))⁻¹)).mpr ht |>.trans_eq
      (inv_inv _)
  have hri : (r ^ d)⁻¹ ≤ (N : ℝ)^(c * d) := by
    have ht := pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hrc d
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, neg_mul, Real.rpow_neg hN0.le] at ht
    exact (inv_le_inv₀ (pow_pos hr d)
      (by positivity : (0:ℝ) < ((N : ℝ) ^ (c * d))⁻¹)).mpr ht |>.trans_eq (inv_inv _)
  have hp : 0 ≤ qasmA CA := by unfold qasmA; positivity
  have h1 : afieldBndU CA 1 δ H M (alpha d e) N * b⁻¹ * (r ^ d)⁻¹ ≤
      qasmA CA * (N : ℝ)^(p + c * beta e + c * d) := by
    rw [Real.rpow_add hN0,Real.rpow_add hN0,← mul_assoc,← mul_assoc]
    gcongr
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) hPg hP (sq_nonneg _)).trans ?_
  have h2 : 1 ≤ H^(-e) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hH hH1 (neg_nonpos.mpr he.le)
  calc
    _ = qasmA CA ^ 2 * Cg * ((N : ℝ)^(-(1/2 : ℝ)))^2 := by
      rw [mul_pow, mul_mul_mul_comm, ← Real.rpow_natCast ((N:ℝ)^(p + c * beta e + c * d)), ← Real.rpow_mul hN0.le,
        ← Real.rpow_add hN0, ← Real.rpow_natCast ((N : ℝ)^(-(1/2 : ℝ))), ← Real.rpow_mul hN0.le]
      congr 2
      unfold p qasmPower
      push_cast
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) h2) 2) (by positivity)

theorem qasm_absorb {e r b H M δ CA C Cg P h : ℝ}
    (hd : 1 ≤ d) (hN : (0 : ℝ) < N) (hr : 0 < r) (hh : 0 < h)
    (hC : 0 ≤ C) (hg : 0 ≤ Cg)
    (hbad : (afieldBndU CA 1 δ H M (alpha d e) N * b⁻¹ * (r ^ d)⁻¹)^2 * P ≤
      (qasmA CA)^2 * Cg * ((N : ℝ)^(-(1/2 : ℝ)) * H^(-e))^2) :
    let Λ : ℝ := 1 / (N * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h) + 1 / Real.sqrt N +
          Real.sqrt (h * H / (N * r))
    let Dp : ℝ := Acal d e N r * h ^ 2 * ((N : ℝ)^(-(1/2 : ℝ)) * H^(-e)) / r
    C * Dp ^ 2 * (1 / N + 1 / (N ^ 2 * r ^ (d - 1) * h)) +
      C * (Acal d e N r * h ^ 2 * afieldBndU CA 1 δ H M (alpha d e) N / r) ^ 2 *
        (b⁻¹ ^ 2 * P / (N * (r ^ d) ^ 2)) ≤
      (C * (1 + qasmA CA ^ 2 * Cg)) * (Dp * Λ)^2 := by
  intro Λ Dp
  obtain ⟨h1,h2,-⟩ := tasm_lam_sq hd hN hr hh
  have hΛ : 1 / (N : ℝ) + 1 / ((N : ℝ)^2 * r^(d-1) * h) ≤ Λ^2 := by
    let x := 1 / ((N : ℝ) * r ^ (((d : ℝ) - 1) / 2) * Real.sqrt h)
    let y := 1 / Real.sqrt (N : ℝ)
    rw [← h1,← h2]
    refine le_trans (b := (x+y)^2) ?_ (pow_le_pow_left₀ (by unfold x y; positivity)
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)) _)
    change y^2 + x^2 ≤ _
    nlinarith [show 0 ≤ x*y by unfold x y; positivity]
  have hΛ' : 1 / (N : ℝ) ≤ Λ^2 := (le_add_of_nonneg_right (by positivity)).trans hΛ
  have hbad' := mul_le_mul_of_nonneg_left hbad
    (show 0 ≤ C * (Acal d e N r * h^2 / r)^2 / N by positivity)
  let U := C * Dp^2
  let V := C * Dp^2 * (qasmA CA^2 * Cg)
  refine le_trans (b := U * Λ^2 + V * Λ^2) (add_le_add
    (mul_le_mul_of_nonneg_left hΛ (by positivity)) ?_) ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hΛ' (show 0 ≤ V by unfold V; positivity))
    unfold V Dp
    convert hbad' using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev, inv_pow] <;> ring
  · unfold U V
    exact le_of_eq (by ring)

#print axioms qasm_bad
#print axioms qasm_absorb
end KineticRiesz.Impl.LaneC.PropGradientAux
end
