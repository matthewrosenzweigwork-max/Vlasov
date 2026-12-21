module
public import KineticRiesz.Pro.MainCDelete
public import KineticRiesz.Impl.LaneC.PropGradientHilbertMom

/-! First moment of a sum of independent, centered, square-integrable coordinates.
No boundedness of the true velocity score is required. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneB.LemStats

lemma sq_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : MemLp g 2 μ) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)]
  exact lintegral_congr fun x => by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem sum_centered_L1 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {g : X → ℝ} (hm : Measurable g) (h0 : ∫ x, g x ∂μ = 0)
    {C : ℝ} (hC : 0 ≤ C) (h2 : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (C^2)) (N : ℕ) :
    ∫⁻ Z, ‖∑ i, g (Z i)‖ₑ ∂Measure.pi (fun _ : Fin N => μ) ≤ ENNReal.ofReal (Real.sqrt N * C) := by
  let P := Measure.pi (fun _ : Fin N => μ)
  let G := fun (Z : Fin N → X) => ∑ i, g (Z i)
  have hg : MemLp g 2 μ := by
    change eLpNorm g 2 μ < ⊤
    rw [Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hm.aestronglyMeasurable] at h2
    by_contra! htop
    rw [top_le_iff.mp htop] at h2
    simp at h2
  have hg' (i : Fin N) : MemLp (fun Z : Fin N → X => g (Z i)) 2 P :=
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => μ) i)
  have hG : MemLp G 2 P := memLp_finsetSum _ (fun i _ => hg' i)
  have hint (i j : Fin N) : Integrable (fun Z : Fin N → X => g (Z i) * g (Z j)) P :=
    (hg' i).integrable_mul (hg' j)
  have he (i : Fin N) : (∫ Z, ∑ j, g (Z i) * g (Z j) ∂P) = ∫ x, g x ^ 2 ∂μ := by
    rw [integral_finsetSum _ fun j _ => hint i j, Finset.sum_eq_single i]
    · simp_rw [← sq]
      exact integral_comp_eval μ i (hm.stronglyMeasurable.pow 2)
    · intro j _ hji
      exact integral_mul_eq_zero_of_centered (fun _ : Fin N => μ) i (hint i j)
        (fun Z y => by rw [Function.update_of_ne hji])
        (Eventually.of_forall fun Z => by simp only [Function.update_self,h0])
    · simp
  have hG2 : (∫ Z, G Z ^ 2 ∂P) = N * ∫ x, g x ^ 2 ∂μ := by
    simp only [G,sq]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j)),
      Finset.sum_congr rfl (fun i _ => he i),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [sq]
  rw [sq_lintegral hg] at h2
  change ∫⁻ Z, ‖G Z‖ₑ ∂P ≤ _
  rw [← eLpNorm_one_eq_lintegral_enorm hG.aestronglyMeasurable]
  refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  have he (x : ℝ≥0∞) : (x ^ 2) ^ (1/2:ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [← he (eLpNorm G 2 P),← he (ENNReal.ofReal (Real.sqrt N * C))]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [← Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hG.aestronglyMeasurable, sq_lintegral hG, hG2,
    ← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact mul_le_mul_right h2 _

end KineticRiesz.Pro.MainC
