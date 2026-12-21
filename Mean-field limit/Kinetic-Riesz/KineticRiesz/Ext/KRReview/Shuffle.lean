module
public import KineticRiesz.Ext.KRReview.Good

/-! Uniform shuffling of groups can precede the final uniform permutation.
This removes any need for a covariance hypothesis on a chosen orbit map. -/
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Filter Real InformationTheory KineticRiesz KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal Nat

variable {d n : ℕ}

abbrev Groups (n : ℕ) := Equiv.Perm (Fin n)
variable (P : Measure (Config d (2*n)))

@[expose] def shuffle : Measure (Config d (2*n)) :=
  ((Finset.univ : Finset (Groups n)).card : ℝ≥0∞)⁻¹ •
    ∑ τ : Groups n, P.map (compPerm (grpLift τ))

theorem shuffle_invariant (τ : Groups n) : (shuffle P).map (compPerm (grpLift τ)) = shuffle P := by
  classical
  have ht := (compPerm (α := Phase d) (grpLift (m := 2) τ)).measurable
  rw [shuffle, Measure.map_smul _ ht.aemeasurable, Measure.map_finset_sum (hf := ht.aemeasurable)]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => ?_)
  rw [Measure.map_map ht (compPerm _).measurable]
  congr 1
  funext Z i
  change Z (grpLift σ (grpLift τ i)) = Z (grpLift (σ * τ) i)
  congr 1
  apply finProdFinEquiv.symm.injective
  simp only [symm_grpLift_apply, Equiv.Perm.mul_apply]

theorem shuffle_prob [IsProbabilityMeasure P] : IsProbabilityMeasure (shuffle P) := by
  have hp : ∀ τ : Groups n, IsProbabilityMeasure (P.map (compPerm (grpLift τ))) := fun τ =>
    (Measure.isProbabilityMeasure_map_iff (compPerm _).measurable.aemeasurable).2 inferInstance
  exact isProbabilityMeasure_avg (fun τ : Groups n => P.map (compPerm (grpLift τ))) _
    Finset.univ_nonempty

theorem shuffle_kl (fc : Phase d → ℝ) [IsProbabilityMeasure (densMeas fc)] [IsProbabilityMeasure P] :
    klDiv (shuffle P) (prodLaw fc (2*n)) ≤ klDiv P (prodLaw fc (2*n)) := by
  classical
  have : IsProbabilityMeasure (prodLaw fc (2*n)) := by unfold prodLaw; infer_instance
  have hp : ∀ τ : Groups n, IsProbabilityMeasure (P.map (compPerm (grpLift τ))) := fun τ =>
    (Measure.isProbabilityMeasure_map_iff (compPerm _).measurable.aemeasurable).2 inferInstance
  refine (klDiv_avg_le (prodLaw fc (2*n)) (fun τ : Groups n => P.map (compPerm (grpLift τ))) _
    Finset.univ_nonempty).trans ?_
  set S : Finset (Groups n) := Finset.univ
  have hc : (S.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.univ_nonempty (α := Groups n)).card_pos.ne'
  calc _ ≤ (S.card : ℝ≥0∞)⁻¹ * ∑ _τ ∈ S, klDiv P (prodLaw fc (2*n)) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply Finset.sum_le_sum
        intro τ _
        have h := klDiv_map_le P (prodLaw fc (2*n)) (compPerm (grpLift τ)).measurable
        unfold prodLaw at *
        rw [pi_map_compPerm] at h
        exact h
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hc
        (ENNReal.natCast_ne_top _), one_mul]

theorem shuffle_sum {k : ℕ} (e : Fin k → Fin (2*n)) (S : Finset (Groups (2*n)))
    (hS : ∀ τ : Groups n, ∀ σ, σ ∈ S ↔ grpLift τ * σ ∈ S) :
    ∑ σ ∈ S, (shuffle P).map (fun Z (i : Fin k) => Z (σ (e i))) =
      ∑ σ ∈ S, P.map (fun Z (i : Fin k) => Z (σ (e i))) := by
  classical
  let μ := fun σ : Groups (2*n) => P.map (fun Z (i : Fin k) => Z (σ (e i)))
  set T : Finset (Groups n) := Finset.univ
  let a : ℝ≥0∞ := (T.card : ℝ≥0∞)⁻¹
  have hσ (σ : Groups (2*n)) :
      (shuffle P).map (fun Z (i : Fin k) => Z (σ (e i))) = a • ∑ τ ∈ T, μ (grpLift τ * σ) := by
    have hm : Measurable (fun Z : Config d (2*n) => fun i : Fin k => Z (σ (e i))) :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    rw [shuffle, Measure.map_smul _ hm.aemeasurable, Measure.map_finset_sum (hf := hm.aemeasurable)]
    congr 1
    apply Finset.sum_congr rfl
    intro τ _
    rw [Measure.map_map hm (compPerm _).measurable]
    rfl
  have hτ (τ : Groups n) : ∑ σ ∈ S, μ (grpLift τ * σ) = ∑ σ ∈ S, μ σ := by
    exact Finset.sum_equiv (Equiv.mulLeft (grpLift τ)) (hS τ) (fun _ _ => rfl)
  simp only [hσ, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hc : (T.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.univ_nonempty (α := Groups n)).card_pos.ne'
  simp only [hτ, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, a,
    ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), one_smul]
  rfl

#print axioms shuffle_sum
#print axioms shuffle_kl
#print axioms shuffle_invariant
end KineticRiesz.Pro.Round
