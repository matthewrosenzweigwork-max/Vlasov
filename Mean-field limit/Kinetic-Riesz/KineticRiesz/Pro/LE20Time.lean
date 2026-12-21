module

public import KineticRiesz.Pro.LE20Arith

set_option autoImplicit false

public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneP.LemEst

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF

noncomputable section

/-- Uniform time-integral constant. -/
@[expose] def le20TimeConst (p a R0 Cg Vol C14 A θ Q0 : ℝ) : ℝ :=
  Cg * (Vol * C14 * (A * (1 + θ)) * (2 + 4 * R0) ^ (p - a) * 2 ^ (1 + p - a)) + Cg * (2 * Q0)

/-- Cost of a hit at a given time lag. -/
@[expose] def le20Cost (p a R0 Vol C14 A θ b u : ℝ) : ℝ :=
  Vol * (C14 * kerMin p (u / b)) * (A * (2 * b + 4 * R0 * u) ^ p +
    A * θ * (2 * b + 4 * R0 * u) ^ (p - a))

theorem le20_time {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (F : X → X → ℝ≥0∞) (I : ℝ → X → X → ℝ≥0∞)
    (hF : Measurable (fun x : X × X => F x.1 x.2))
    (hI : Measurable (fun x : ℝ × (X × X) => I x.1 x.2.1 x.2.2))
    {b a p R0 Cg Vol C14 A θ Q0 : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (ha1 : 1 ≤ a) (hap : a ≤ p)
    (hR0 : 0 ≤ R0) (hCg : 0 ≤ Cg) (hVol : 0 ≤ Vol) (hC14 : 0 ≤ C14) (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (hQ0 : 0 ≤ Q0) (hρ : ∀ u ∈ Ioc 0 (Real.sqrt b), 2 * b + 4 * R0 * u ≤ 1)
    (hQu : ∀ u ∈ Ioc 0 (Real.sqrt b), (∫⁻ z', ∫⁻ z, F z z' * I u z z' ∂μ ∂μ) ≤
      ENNReal.ofReal (le20Cost p a R0 Vol C14 A θ b u))
    (hQ : (∫⁻ z', ∫⁻ z, F z z' ∂μ ∂μ) ≤ ENNReal.ofReal Q0) :
    (∫⁻ z', ∫⁻ z, F z z' * (∫⁻ u in Ioc 0 (Real.sqrt b),
      ENNReal.ofReal (Cg * b ^ (-a) * (1 + u / b)) * (I u z z' + ENNReal.ofReal (b ^ p))) ∂μ ∂μ) ≤
    ENNReal.ofReal (le20TimeConst p a R0 Cg Vol C14 A θ Q0 * b ^ (1 / 2 + p - 2 * a)) := by
  have hm : Measurable (fun u : ℝ => ENNReal.ofReal (Cg * b ^ (-a) * (1 + u / b))) := by fun_prop
  rw [tonelli_assembly μ F I _ _ _ hF hI hm]
  set C := le20TimeConst p a R0 Cg Vol C14 A θ Q0 with hC
  have hC0 : 0 ≤ C := by rw [hC]; unfold le20TimeConst; positivity
  refine le_trans (b := ∫⁻ _u in Ioc 0 (Real.sqrt b), ENNReal.ofReal (C * b ^ (p - 2 * a))) ?_ ?_
  · apply setLIntegral_mono' measurableSet_Ioc
    intro u hu
    have hu0 := hu.1
    have hU := kerMin_nonneg p (u / b)
    have hcost : 0 ≤ le20Cost p a R0 Vol C14 A θ b u := by unfold le20Cost; positivity
    have hcu : 0 ≤ Cg * b ^ (-a) * (1 + u / b) := by positivity
    refine le_trans (mul_le_mul_right (add_le_add (hQu u hu) (mul_le_mul_right hQ _)) _) ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _), ← ENNReal.ofReal_add hcost (by positivity),
      ← ENNReal.ofReal_mul hcu]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_add, hC, le20TimeConst, add_mul]
    exact add_le_add (term_one_arith hb (hρ u hu) hu0 hR0 ha1 hap hCg hVol hC14 hA hθ)
      (term_two_arith hb hb1 hu0 hu.2 ha1 hCg hQ0)
  · rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
      Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hb]
    exact le_of_eq (by congr 3; ring)

end

end KineticRiesz.Impl.LaneP.LemEst
