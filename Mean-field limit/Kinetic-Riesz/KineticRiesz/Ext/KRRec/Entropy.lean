module
public import KineticRiesz.Ext.KRRec.Cost
public import KineticRiesz.Impl.LaneG.FailEntMixUpper
public import KineticRiesz.Impl.LaneC.FailIII.I3SCore
public import KineticRiesz.LaneG.FailureFcircGen
public import KineticRiesz.LaneG.FailureAssemblyEnergy
public import KineticRiesz.LaneG.RoundLaw
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round
open InformationTheory ProbabilityTheory Real

@[expose] def mixed (D : FailData d) (s lam h : ℝ) (j : ℕ) (A : Set (Fin n → Param d))
    (X : (Fin n → Param d) → Config d (2*n)) :=
  endpoints s lam h (((iid D j n)[|A]).map X)

lemma roundLawGen_eq (D : FailData d) (s lam a : ℝ) (j : ℕ) (A : Set (Fin n → Param d))
    (X : (Fin n → Param d) → Config d (2*n)) :
    roundLawGen s lam a (params D j) (fun w => w ∈ A) X =
    symmLaw (mixed D s lam (stepH a (2*n)) j A X) := rfl

lemma shape_KL_of_vol {μ : Measure (Config d N)} [IsProbabilityMeasure μ]
    {f : Phase d → ℝ} (hf : IsProbDensity f) {K b : ℝ} (hK : 0 ≤ K) (hb : 0 < b)
    (hμ : ∀ U, MeasurableSet U → μ U ≤ ENNReal.ofReal K * volume U)
    (hpos : ∀ᵐ Z ∂symmLaw μ, ∀ i, b ≤ f (Z i)) :
    (∃ g : Config d N → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ Z, g Z ∈ Icc 0 C) ∧
      symmLaw μ = (prodLaw f N).withDensity fun Z => ENNReal.ofReal (g Z)) ∧
    klDiv (symmLaw μ) (prodLaw f N) ≤ ENNReal.ofReal (log (K / b ^ N)) ∧
    klDiv μ (prodLaw f N) ≤ ENNReal.ofReal (log (K / b ^ N)) := by
  have := isProbabilityMeasure_symmLaw μ
  have hσ := symmLaw_le_of_le hμ
  refine ⟨exists_relDens_of_ae hf hb hσ hpos,
    klDiv_le_of_carrier_ae hf MeasurableSet.univ hK hb (fun U hU => by simpa using hσ U hU)
      (by simp) hpos,
    klDiv_le_of_carrier_ae hf MeasurableSet.univ hK hb (fun U hU => by simpa using hμ U hU)
      (by simp) ?_⟩
  rw [ae_iff] at hpos ⊢
  set V := toMeasurable (symmLaw μ) {Z | ¬ ∀ i, b ≤ f (Z i)}
  have hVm : MeasurableSet V := measurableSet_toMeasurable _ _
  have hV0 : μ V = 0 := measure_eq_zero_of_symmLaw hVm (by rw [measure_toMeasurable]; exact hpos)
  exact measure_mono_null (subset_toMeasurable _ _) hV0

end KineticRiesz.Pro.Round.Recovery

