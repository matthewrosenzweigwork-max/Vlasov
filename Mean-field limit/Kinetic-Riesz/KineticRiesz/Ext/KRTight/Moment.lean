module
public import KineticRiesz.Impl.LaneC.PropGradientHilbertMom

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open KineticRiesz.Impl.LaneC.PropGradientAux
variable {X : Type} [MeasurableSpace X]

def centeredSum (g : X → E) (N : ℕ) (Z : Fin N → X) :=
  ((Real.sqrt N)⁻¹ : ℂ) • ∑ i, g (Z i)

theorem centeredSum_tail (μ : Measure X) [IsProbabilityMeasure μ]
    {g : X → E} (hg : StronglyMeasurable g) {b : ℝ} (hb : ∀ x, ‖g x‖ ≤ b)
    (h0 : ∫ x, g x ∂μ = 0) (N : ℕ) {δ ε : ℝ} (hδ : 0 < δ)
    (hs : ∫ x, ‖g x‖ ^ 2 ∂μ ≤ ε * δ^2) :
    (Measure.pi (fun _ : Fin N => μ)) {Z | δ < ‖centeredSum g N Z‖} ≤ ENNReal.ofReal ε := by
  let P := Measure.pi (fun _ : Fin N => μ)
  let G := fun Z => ‖centeredSum g N Z‖ ^ 2
  have hG : Integrable G P := by
    have hg' : MemLp g 2 μ :=
      (memLp_const b).mono' hg.aestronglyMeasurable (Eventually.of_forall hb)
    have hi (i : Fin N) : MemLp (fun Z : Fin N → X => g (Z i)) 2 P :=
      hg'.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => μ) i)
    have hL : MemLp (centeredSum g N) 2 P :=
      (memLp_finsetSum Finset.univ (fun i _ => hi i)).const_smul ((Real.sqrt N)⁻¹ : ℂ)
    exact hL.integrable_norm_pow (by norm_num)
  have he : (∫ Z, G Z ∂P) ≤ ε * δ^2 := by
    have hsum : (∫ Z, ‖∑ i, g (Z i)‖ ^ 2 ∂P) = N * ∫ x, ‖g x‖ ^ 2 ∂μ := by
      let := InnerProductSpace.rclikeToReal ℂ E
      simpa only [Finset.card_univ,Fintype.card_fin] using
        sum_centered_sq μ hg hb h0 (Finset.univ : Finset (Fin N))
    simp only [G,centeredSum,norm_smul,mul_pow]
    rw [integral_const_mul,hsum]
    by_cases hN : N = 0
    · subst N
      simp only [Nat.cast_zero,zero_mul,mul_zero]
      exact (integral_nonneg (fun x => sq_nonneg _)).trans hs
    · simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]
      exact hs
  have hi := (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
    (fun Z => sq_nonneg ‖centeredSum g N Z‖)) hG (δ^2)).trans he
  rw [mul_comm ε] at hi
  have hu := le_of_mul_le_mul_left hi (by positivity)
  refine le_trans (measure_mono ?_) (show P {Z | δ ^ 2 ≤ G Z} ≤ ENNReal.ofReal ε from ?_)
  · intro Z hZ
    exact pow_le_pow_left₀ hδ.le (le_of_lt hZ) _
  · rw [← ENNReal.ofReal_toReal (measure_ne_top P {Z | δ ^ 2 ≤ G Z})]
    exact ENNReal.ofReal_le_ofReal hu
#print axioms centeredSum_tail
end KineticRiesz.Pro.Fluct
