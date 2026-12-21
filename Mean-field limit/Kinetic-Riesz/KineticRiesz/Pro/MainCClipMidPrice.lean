module
public import KineticRiesz.Pro.MainCClipMidProj

/-! Numerical rate for the velocity-range projection. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
variable {d N : ℕ} {A G C W CK e s r t u h : ℝ} {D : ℝ≥0∞}

def midProjCoef (A G C W CK s : ℝ) := 12*(2*(markC W CK s)^2 * (2*(A+G)) + 3*C^2)

theorem midProjCost_le (N : ℕ) (hA : 0 ≤ A) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hr : r ∈ Ioc (0:ℝ) 1) (hh : 0 < h) (ht : t-u ≤ h)
    (hα : 1+s ≤ alpha d e) (hD : D ≤ ENNReal.ofReal (G*r^(2*d))) :
    let J := ENNReal.ofReal (C * r^rho d e)
    let L := ENNReal.ofReal (markScale W CK s r)
    12*(N:ℝ≥0∞)*midProjCost (J * ENNReal.ofReal h) J (L * L * singleCost d A r (t-u) D) ≤
      ENNReal.ofReal (midProjCoef A G C W CK s * N * (r^rho d e)^2 * h) := by
  intro J L
  have hrp := hr.1
  have hW : 0 ≤ markC W CK s := abs_nonneg _
  have hM := ENNReal.ofReal_le_ofReal (markScale_le W CK hα hr)
  have he : L * L * singleCost d A r (t-u) D ≤
      ENNReal.ofReal ((markC W CK s)^2 * (2*(A+G)) * (r^rho d e)^2 * h) := by
    have hS := (singleCost_le (h:=t-u) hA hG hrp hD).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht (by positivity)))
    refine (mul_le_mul' (mul_le_mul' hM hM) hS).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← (mark_powers d e hrp).1]
    exact le_of_eq (by congr 1; ring)
  have hJ : J * (J * ENNReal.ofReal h) = ENNReal.ofReal (C^2 * (r^rho d e)^2 * h) := by
    unfold J
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [midProjCost,hJ]
  refine (mul_le_mul_right (add_le_add (add_le_add (add_le_add he le_rfl)
    (add_le_add he le_rfl)) le_rfl) _).trans ?_
  rw [← ENNReal.ofReal_ofNat 12,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),midProjCoef]
  exact le_of_eq (by congr 1; ring)

#print axioms midProjCost_le
end KineticRiesz.Pro.MainC
