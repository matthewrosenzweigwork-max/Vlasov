module
public import KineticRiesz.Impl.LaneC.LemFieldderGeneric
public import KineticRiesz.Impl.LaneC.ShiftsKdiff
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

section
variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {i j : Fin N} {S R : E → ℝ≥0∞} {I : (Fin N → E) → ℝ≥0∞}

theorem offpair_good (hij : i ≠ j) (hS : Measurable S) (hR : Measurable R)
    (hI : Measurable I) (D : E → (Fin N → E) → ℝ≥0∞)
    (hDm : Measurable (Function.uncurry D))
    (hi : ∀ x Z y, D x (Function.update Z i y) = D x Z)
    (hj : ∀ x Z y, D x (Function.update Z j y) = D x Z)
    {A B : ℝ≥0∞} (hA : ∀ Z, ∫⁻ y, I (Function.update Z j y) * R y ∂μ ≤ A)
    (hB : ∀ x, ∫⁻ Z, D x Z ∂Measure.pi (fun _ => μ) ≤ B) :
    ∫⁻ Z, I Z * S (Z i) * R (Z j) * D (Z i) Z ∂Measure.pi (fun _ => μ) ≤
      A * (∫⁻ x, S x ∂μ) * B := by
  have hm : Measurable (fun Z => D (Z i) Z) := hDm.comp (show Measurable (fun Z : Fin N → E => (Z i,Z)) by fun_prop)
  have hg : Measurable (fun Z => I Z * S (Z i) * R (Z j) * D (Z i) Z) :=
    ((hI.mul (hS.comp (measurable_pi_apply i))).mul (hR.comp (measurable_pi_apply j))).mul hm
  have h1 : (∫⁻ Z, S (Z i) * D (Z i) Z ∂Measure.pi (fun _ => μ)) ≤
      (∫⁻ x, S x ∂μ) * B := by
    erw [lintegral_pi_update (fun _ => μ) i (show Measurable (fun Z => S (Z i) * D (Z i) Z) from (hS.comp (measurable_pi_apply i)).mul hm)]
    simp only [Function.update_self, hi]
    have hm' : Measurable (Function.uncurry (fun x Z => S x * D x Z)) :=
      (hS.comp measurable_fst).mul hDm
    erw [←lintegral_lintegral_swap hm'.aemeasurable, ← lintegral_mul_const _ hS]
    exact lintegral_mono fun x => by
      erw [lintegral_const_mul _ (show Measurable (D x) from hDm.comp (show Measurable (fun Z : Fin N → E => (x,Z)) by fun_prop))]
      exact mul_le_mul_right (hB x) _
  erw [lintegral_pi_update _ j hg, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right h1 A)
  erw [← lintegral_const_mul A ((hS.comp (measurable_pi_apply i)).mul hm)]
  refine lintegral_mono fun Z => ?_
  simp only [Function.update_self,Function.update_of_ne hij,hj]
  simp_rw [mul_right_comm (I _) (S _) (R _), mul_assoc (I _ * _) (S _)]
  erw [lintegral_mul_const _ ((hI.comp (show Measurable (fun y => Function.update Z j y) by fun_prop)).mul hR)]
  exact mul_le_mul_left (hA Z) _

theorem partner_good (hij : i ≠ j) (hS : Measurable S) (hR : Measurable R)
    (hI : Measurable I) {L : E → E → ℝ≥0∞} (hL : Measurable (Function.uncurry L))
    {A : ℝ≥0∞} (hA : ∀ Z, ∫⁻ y, I (Function.update Z j y) * R y * L (Z i) y ∂μ ≤ A) :
    ∫⁻ Z, I Z * S (Z i) * R (Z j) * L (Z i) (Z j) ∂Measure.pi (fun _ => μ) ≤
      A * (∫⁻ x, S x ∂μ) := by
  have hg : Measurable (fun Z => I Z * S (Z i) * R (Z j) * L (Z i) (Z j)) :=
    ((hI.mul (hS.comp (measurable_pi_apply i))).mul (hR.comp (measurable_pi_apply j))).mul
      (hL.comp (show Measurable (fun Z : Fin N → E => (Z i,Z j)) by fun_prop))
  erw [lintegral_pi_update _ j hg, ←lintegral_pi_single μ i hS,
    ←lintegral_const_mul A (show Measurable (fun Z : Fin N → E => S (Z i)) from hS.comp (measurable_pi_apply i))]
  refine lintegral_mono fun Z => ?_
  simp only [Function.update_self, Function.update_of_ne hij]
  simp_rw [mul_right_comm (I _) (S _) (R _), mul_right_comm (I _ * R _) (S _) (L _ _)]
  have hU : Measurable fun y => Function.update Z j y := by fun_prop
  erw [lintegral_mul_const _ (((hI.comp hU).mul hR).mul (show Measurable (L (Z i)) from hL.comp (show Measurable (fun y : E => (Z i,y)) by fun_prop)))]
  exact mul_le_mul_left (hA Z) _
end

#print axioms offpair_good
#print axioms partner_good
end KineticRiesz.Pro.MainC
