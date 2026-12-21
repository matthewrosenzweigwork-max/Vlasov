module

public import KineticRiesz.LaneG.FailureRestore
public import KineticRiesz.Frozen.LaneG.MixLaw

/-!
# th:failure, node F6a: the law eq:two as a measure (generic layer)

Source l.5777-5779: "Use as initial data with equal probabilities `Z(−h)` or `S Z(h)` and permute
labels uniformly." Here the time-zero law `μ` and the two endpoint maps are arbitrary measurable
inputs; the concrete group law and the exact flows are plugged in by F6b. Exports: the uniform label
permutation `symmLaw`, the eq:two law `eqTwoLaw`, probability and symmetry.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set KineticRiesz.LaneG
open scoped ENNReal

variable {d N : ℕ}

/-- Uniform relabelling: the average of the images under all label permutations. -/
@[expose] def symmLaw (μ : Measure (Config d N)) : Measure (Config d N) :=
  ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) •
    ∑ σ : Equiv.Perm (Fin N), μ.map (fun Z : Config d N => Z ∘ σ)

theorem measurable_comp_perm (σ : Equiv.Perm (Fin N)) :
    Measurable (fun Z : Config d N => Z ∘ σ) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)

theorem symmLaw_apply (μ : Measure (Config d N)) {A : Set (Config d N)} (hA : MeasurableSet A) :
    symmLaw μ A = ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) *
      ∑ σ : Equiv.Perm (Fin N), μ ((fun Z : Config d N => Z ∘ σ) ⁻¹' A) := by
  rw [symmLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Measure.map_apply (measurable_comp_perm σ) hA]

theorem isProbabilityMeasure_symmLaw (μ : Measure (Config d N)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symmLaw μ) := by
  constructor
  rw [symmLaw_apply μ MeasurableSet.univ]
  simp only [preimage_univ, measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _)

theorem isSymmetric_symmLaw (μ : Measure (Config d N)) : IsSymmetric (symmLaw μ) := by
  intro τ
  ext A hA
  rw [Measure.map_apply (measurable_comp_perm τ) hA,
    symmLaw_apply μ (measurable_comp_perm τ hA), symmLaw_apply μ hA]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  rfl

/-- The law eq:two: equal-weight mixture of the images of `μ` under `Φm` (data `Z(−h)`) and under
`S ∘ Φp` (data `S Z(h)`), then uniform relabelling. -/
@[expose] def eqTwoLaw (S : Pos d ≃ₗᵢ[ℝ] Pos d) (μ : Measure (Config d N))
    (Φm Φp : Config d N → Config d N) : Measure (Config d N) :=
  symmLaw (mixLaw (μ.map Φm) (μ.map fun Z i => ((S (Φp Z i).1), S (Φp Z i).2)))

theorem isSymmetric_eqTwoLaw (S : Pos d ≃ₗᵢ[ℝ] Pos d) (μ : Measure (Config d N))
    (Φm Φp : Config d N → Config d N) : IsSymmetric (eqTwoLaw S μ Φm Φp) :=
  isSymmetric_symmLaw _

theorem measurable_phaseMap (S : Pos d ≃ₗᵢ[ℝ] Pos d) :
    Measurable (fun Z : Config d N => fun i => (S (Z i).1, S (Z i).2)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact (S.continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
    (S.continuous.measurable.comp (measurable_snd.comp (measurable_pi_apply i)))

theorem isProbabilityMeasure_eqTwoLaw (S : Pos d ≃ₗᵢ[ℝ] Pos d) (μ : Measure (Config d N))
    [IsProbabilityMeasure μ] (Φm Φp : Config d N → Config d N) :
    IsProbabilityMeasure (eqTwoLaw S μ Φm Φp) := by
  have : IsProbabilityMeasure (mixLaw (μ.map Φm)
      (μ.map fun Z i => ((S (Φp Z i).1), S (Φp Z i).2))) := by
    constructor
    rw [mixLaw, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  exact isProbabilityMeasure_symmLaw _

end KineticRiesz.Impl.LaneG.Failure
