module

public import KineticRiesz.Impl.LaneC.SquareRows

/-! Centering a one-sided small remainder and multiplying by the temperature.
The smallness condition is independent of system size. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneC.Elimination
open MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {A : X → X → ℝ} {r : ℝ}

theorem Rows.centerMeas (h : Rows μ A r) :
    Measurable (Function.uncurry (Elimination.centered μ A)) :=
  ((h.meas.sub (h.potMeas.comp measurable_fst)).sub (h.potMeas.comp measurable_snd)).add
    measurable_const

theorem center_square_raw (u p q I : ℝ) (hp : |p| ≤ r) (hq : |q| ≤ r) (hi : |I| ≤ r) :
    (u - p - q + I) ^ 2 ≤ 4 * (u ^ 2 + 3 * r ^ 2) := by
  have aux (x : ℝ) (hx : |x| ≤ r) : x ^ 2 ≤ r ^ 2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hx 2)
  nlinarith [aux p hp, aux q hq, aux I hi, sq_nonneg (u+p), sq_nonneg (q+I),
    sq_nonneg ((u-p)+(q-I))]

theorem Rows.centerSquare (h : Rows μ A r) (x : X) :
    Integrable (fun y => Elimination.centered μ A x y ^ 2) μ ∧
      (∫ y, Elimination.centered μ A x y ^ 2 ∂μ) ≤ (4*r) ^ 2 := by
  have hm : Measurable (Elimination.centered μ A x) :=
    h.centerMeas.comp ((measurable_const (a := x)).prodMk measurable_id)
  have hpt (y : X) : Elimination.centered μ A x y ^ 2 ≤ 4 * (A x y ^ 2 + 3 * r ^ 2) :=
    center_square_raw _ _ _ _ (h.potAbs x) (h.potAbs y) h.avgAbs
  have hi : Integrable (fun y => 4 * (A x y ^ 2 + 3 * r ^ 2)) μ :=
    ((h.sqInt x).add (integrable_const _)).const_mul _
  have hj : Integrable (fun y => Elimination.centered μ A x y ^ 2) μ :=
    hi.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt y)
  refine ⟨hj,(integral_mono hj hi hpt).trans ?_⟩
  rw [integral_const_mul, integral_add (h.sqInt x) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  linarith [h.sq x]

theorem Rows.tilt_small (h : Rows μ A r) (hn : ∀ x y, 0 ≤ A x y)
    {b₀ : ℝ} (hl : 0 ≤ b₀) (hr : b₀ * (4*r) ≤ 1 / 16) :
    Small μ (fun x y => -b₀ * Elimination.centered μ A x y) (1/16) := by
  have hi (x : X) : Integrable (fun y => (-b₀ * Elimination.centered μ A x y) ^ 2) μ := by
    simp only [mul_pow]
    exact (h.centerSquare x).1.const_mul _
  refine ⟨by norm_num,by norm_num,measurable_const.mul h.centerMeas,?_,?_,?_,hi,?_⟩
  · intro x y
    rw [h.centered.symm x y]
  · intro x y
    have hlo : -(4*r) ≤ Elimination.centered μ A x y := by
      unfold Elimination.centered center
      linarith [hn x y,le_of_abs_le (h.potAbs x),le_of_abs_le (h.potAbs y),
        (abs_le.mp h.avgAbs).1,h.pos]
    linarith [mul_le_mul_of_nonneg_left hlo hl]
  · intro x
    rw [integral_const_mul, h.centered.zero, mul_zero]
  · intro x
    simp only [mul_pow,even_two.neg_pow]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.centerSquare x).2 (sq_nonneg b₀)).trans ?_
    rw [← mul_pow]
    have hr0 := h.pos
    exact pow_le_pow_left₀ (by positivity) hr _

end KineticRiesz.Impl.LaneC.Elimination
