module
public import KineticRiesz.Impl.LaneC.LemFieldderGeneric
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
open KineticRiesz.Exponents KineticRiesz.Impl.LaneC.ShiftsAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ H α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

theorem bad_power {N q b Ab A Y D C U S : ℝ} {m : ℝ≥0∞}
    (hN : 1 ≤ N) (hq : 0 < q) (hq1 : q ≤ 1)
    (hD : D*q = A + 4*Ab + Y) (hY : 0 ≤ Y)
    (hb : N ^ (-Ab) ≤ b) (hC : 0 ≤ C) (hU : 0 ≤ U) (hS : 0 ≤ S)
    (hm : m ≤ 1) (hB : m ≤ ENNReal.ofReal (S * N ^ (-D))) :
    ENNReal.ofReal (b⁻¹ ^ 4) *
      (m ^ q * ENNReal.ofReal C + m * ENNReal.ofReal (U * N ^ Y)) ≤
    ENNReal.ofReal ((C + U) * S ^ q * N ^ (-A)) := by
  have hn : 0 < N := by linarith
  have hb0 : 0 < b := (Real.rpow_pos_of_pos hn _).trans_le hb
  have hi : b⁻¹ ≤ N ^ Ab := by
    have h := inv_anti₀ (Real.rpow_pos_of_pos hn _) hb
    rwa [Real.rpow_neg hn.le,inv_inv] at h
  have hq' : m ^ q ≤ ENNReal.ofReal (S ^ q * N ^ (-D * q)) := by
    refine (ENNReal.rpow_le_rpow hB hq.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
      Real.mul_rpow hS (by positivity),←Real.rpow_mul hn.le]
  have hq'' : m ≤ ENNReal.ofReal (S ^ q * N ^ (-D * q)) := by
    exact le_trans (by simpa using ENNReal.rpow_le_rpow_of_exponent_ge hm hq1) hq'
  have hC' : C ≤ C * N ^ Y := le_mul_of_one_le_right hC (Real.one_le_rpow hN hY)
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hi 4))
    (add_le_add (mul_le_mul' hq' (ENNReal.ofReal_le_ofReal hC')) (mul_le_mul' hq'' le_rfl))).trans_eq ?_
  rw [←mul_add, ←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  have hp : (N ^ Ab) ^ 4 * N ^ (-D*q) * N ^ Y = N ^ (-A) := by
    rw [← Real.rpow_natCast (N^Ab) 4, ← Real.rpow_mul hn.le,
      ← Real.rpow_add hn, ← Real.rpow_add hn, neg_mul,hD]
    congr 1; push_cast; ring
  rw [← hp]; congr 1; ring

#print axioms bad_power
end KineticRiesz.Pro.MainC
