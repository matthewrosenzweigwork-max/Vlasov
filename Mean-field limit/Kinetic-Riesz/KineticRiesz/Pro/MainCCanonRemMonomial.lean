module
public import KineticRiesz.Pro.MainCParams

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams

theorem projection_monomial {M h₀ : ℝ} (hM : 1 ≤ M) (hh₀ : 0 ≤ h₀)
    (d : ℕ) (e a κ c p : ℝ) :
    let r := M ^ (-c)
    let h := h₀ * r ^ a
    M ^ (3/p-2) * (r ^ (((d : ℝ) - 1) / p + 1 - alpha d e) *
      h ^ (1 / p) * (bb d e κ M r) ^ (-(max (2 - 5 / (2 * p)) 0))) =
      h₀ ^ (1/p) * M ^ scorePowP d e a (1/p) κ c := by
  have hM0 : 0 < M := by linarith
  have hr0 : 0 < M ^ (-c) := Real.rpow_pos_of_pos hM0 _
  dsimp only
  rw [bb_eq_rpow hM,Real.mul_rpow hh₀ (Real.rpow_nonneg hr0.le _)]
  simp only [← Real.rpow_mul hM0.le]
  let X := 3/p-2
  let Y := -c * (((d:ℝ)-1)/p + 1 - alpha d e)
  let Z := -c * a * (1/p)
  let W := -zExpK d e κ c * (-(max (2 - 5 / (2 * p)) 0))
  have hs : M ^ scorePowP d e a (1/p) κ c = M ^ X * M ^ Y * M ^ Z * M ^ W := by
    simp only [← Real.rpow_add hM0]
    congr 1
    unfold X Y Z W scorePowP
    rw [show 5 * (1/p) / 2 = 5 / (2*p) by ring]
    ring
  rw [hs]
  unfold X Y Z W
  ring

theorem projection_mul {N r x X Y : ℝ} {D : ℝ} {F G : ℝ≥0∞}
    (hN : 0 ≤ N) (hr : 0 ≤ r) (hx : 0 ≤ x) (h : N*r ≤ D*x) :
    ENNReal.ofReal (X*N) * (F * (ENNReal.ofReal (Y*r) * G)) ≤
      (ENNReal.ofReal X * (F * (ENNReal.ofReal Y * G)) * ENNReal.ofReal D) *
      ENNReal.ofReal x := by
  rw [ENNReal.ofReal_mul' hN,ENNReal.ofReal_mul' hr]
  calc
    _ = (ENNReal.ofReal X * (F * (ENNReal.ofReal Y * G))) * ENNReal.ofReal (N*r) := by
      rw [ENNReal.ofReal_mul hN]; ring
    _ ≤ _ := by
      rw [mul_assoc _ (ENNReal.ofReal D), ← ENNReal.ofReal_mul' hx]
      apply mul_le_mul_right
      exact ENNReal.ofReal_le_ofReal h

#print axioms projection_monomial
#print axioms projection_mul
end KineticRiesz.Pro.MainC
