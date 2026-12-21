module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# prop:gradient G5 (#intersecting): marginal integrals over the endpoint labels

Generic tools to integrate the endpoint labels of two intersecting pairs first (exterior fixed), for a
product of a common law with a density: the marginal over finitely many labels of the density law is
the marginal of the base law with the product density over the integrated labels; and a bound on a
marginal that is uniform in the remaining labels bounds the full integral (probability laws).
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Finset Function
open scoped ENNReal

variable {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]

/-- `∫⋯∫_S c·F = c·∫⋯∫_S F`. -/
theorem lmarginal_const_mul (μ : ι → Measure X) (S : Finset ι) (c : ℝ≥0∞)
    {F : (ι → X) → ℝ≥0∞} (hF : Measurable F) (x : ι → X) :
    (∫⋯∫⁻_S, (fun Y => c * F Y) ∂μ) x = c * (∫⋯∫⁻_S, F ∂μ) x := by
  unfold lmarginal
  exact lintegral_const_mul c (hF.comp measurable_updateFinset)

/-- The marginal of a product of a law with density `g` is the marginal of the base law with the
product density over the integrated labels. -/
theorem lmarginal_withDensity (ν : Measure X) [SigmaFinite ν] {g : X → ℝ≥0∞} (hg : Measurable g)
    [SigmaFinite (ν.withDensity g)] (S : Finset ι) {F : (ι → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⋯∫⁻_S, F ∂(fun _ => ν.withDensity g) =
      ∫⋯∫⁻_S, (fun Y => (∏ l ∈ S, g (Y l)) * F Y) ∂(fun _ => ν) := by
  induction S using Finset.induction_on with
  | empty => ext x; simp
  | insert j S hj ih =>
    ext x
    have hG : Measurable fun Y : ι → X => (∏ l ∈ S, g (Y l)) * F Y :=
      (Finset.measurable_prod _ fun l _ => hg.comp (measurable_pi_apply l)).mul hF
    have hG' : Measurable fun Y : ι → X => (∏ l ∈ insert j S, g (Y l)) * F Y :=
      (Finset.measurable_prod _ fun l _ => hg.comp (measurable_pi_apply l)).mul hF
    rw [lmarginal_insert _ hF hj x, lmarginal_insert _ hG' hj x]
    have hm : Measurable fun y : X => (∫⋯∫⁻_S, F ∂(fun _ => ν.withDensity g)) (update x j y) :=
      (hF.lmarginal _).comp (measurable_update x)
    rw [lintegral_withDensity_eq_lintegral_mul _ hg hm]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [ih, lmarginal_update_of_notMem hG hj, lmarginal_update_of_notMem hG' hj]
    have e : ((fun Y : ι → X => (∏ l ∈ insert j S, g (Y l)) * F Y) ∘ fun Y => update Y j y) =
        fun Y => g y * ((fun Y : ι → X => (∏ l ∈ S, g (Y l)) * F Y) ∘ fun Y => update Y j y) Y := by
      funext Y
      simp only [comp_apply]
      rw [prod_insert hj, update_self, mul_assoc]
    rw [e, lmarginal_const_mul _ _ _ (hG.comp measurable_update_left)]

/-- A marginal bound that is uniform in the remaining labels bounds the full integral, for a product
of probability laws. -/
theorem lintegral_pi_le_of_lmarginal_le [Fintype ι] (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι) {F : (ι → X) → ℝ≥0∞} (hF : Measurable F)
    {B : ℝ≥0∞} (hB : ∀ x, (∫⋯∫⁻_S, F ∂μ) x ≤ B) :
    ∫⁻ x, F x ∂Measure.pi μ ≤ B := by
  have h := lintegral_le_of_lmarginal_le (μ := μ) S hF (measurable_const (a := B))
    (fun x => (hB x).trans (by
      simp only [lmarginal]
      rw [lintegral_const, measure_univ, mul_one]))
  simpa [lintegral_const, measure_univ] using h

/-- A factor reading only a label outside `S` comes out of the marginal over `S`. -/
theorem lmarginal_mul_left_of_notMem (μ : ι → Measure X) {S : Finset ι} {a : ι} (ha : a ∉ S)
    (φ : X → ℝ≥0∞) {H : (ι → X) → ℝ≥0∞} (hH : Measurable H) (x : ι → X) :
    (∫⋯∫⁻_S, (fun Y => φ (Y a) * H Y) ∂μ) x = φ (x a) * (∫⋯∫⁻_S, H ∂μ) x := by
  unfold lmarginal
  have e : ∀ y : (i : S) → X, updateFinset x S y a = x a := fun y => by
    simp [updateFinset_def, ha]
  simp_rw [e]
  exact lintegral_const_mul _ (hH.comp measurable_updateFinset)

/-- For a product of probability laws, integrating the marginal over `S` gives the full integral. -/
theorem lintegral_pi_eq_lintegral_lmarginal [Fintype ι] (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (S : Finset ι) {F : (ι → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂Measure.pi μ = ∫⁻ x, (∫⋯∫⁻_S, F ∂μ) x ∂Measure.pi μ := by
  refine lintegral_eq_of_lmarginal_eq S hF (hF.lmarginal μ) ?_
  ext x
  have hc : ∀ y : (i : S) → X, (∫⋯∫⁻_S, F ∂μ) (updateFinset x S y) = (∫⋯∫⁻_S, F ∂μ) x :=
    fun y => lmarginal_congr μ F fun i hi => by simp [updateFinset_def, hi]
  rw [show (∫⋯∫⁻_S, (∫⋯∫⁻_S, F ∂μ) ∂μ) x = ∫⁻ y : (i : S) → X,
      (∫⋯∫⁻_S, F ∂μ) (updateFinset x S y) ∂Measure.pi fun i : S => μ i from rfl]
  simp_rw [hc]
  rw [lintegral_const, measure_univ, mul_one]

end KineticRiesz.Impl.LaneC.PropGradientAux
