module
public import KineticRiesz.Ext.KRT8.Joint
public import KineticRiesz.Ext.KRT8.Scalar
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.T8

variable {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [StandardBorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → A}

/-- Conditional centered Gaussianity is closed under convergence in probability. The
exceptional set is chosen before quantifying over the dual. -/
theorem condGaussian_limit [SecondCountableTopology E]
    {X : ℕ → Ω → E} {Y : Ω → E} (hZ : AEMeasurable Z P)
    (hX : ∀ n, AEMeasurable (X n) P) (hY : AEMeasurable Y P)
    (ht : TendstoInMeasure P X atTop Y)
    (hg : ∀ n, ∀ᵐ ω ∂P, IsGaussian (condDistrib (X n) Z P (Z ω)) ∧
      ∀ L : StrongDual ℝ E, ∫ x, L x ∂(condDistrib (X n) Z P (Z ω)) = 0) :
    ∀ᵐ ω ∂P, IsGaussian (condDistrib Y Z P (Z ω)) ∧
      ∀ L : StrongDual ℝ E, ∫ x, L x ∂(condDistrib Y Z P (Z ω)) = 0 := by
  obtain ⟨j,hj⟩ := conditional_subsequence hZ hX hY ht
  filter_upwards [hj, ae_all_iff.mpr hg] with ω hω hgω
  obtain ⟨μ,hμ,hseq,hlim,hconv⟩ := hω
  rw [hlim]
  refine gaussian_limit (P := μ) (X := fun n q => q.1 n) (Y := Prod.snd)
    (tendstoInDistribution_of_ae_tendsto
      (fun n => ((measurable_pi_apply n).comp measurable_fst).aemeasurable)
      measurable_snd.aemeasurable hconv) fun n => ?_
  rw [← hseq n]
  exact hgω (j n)

#check condGaussian_limit
#print axioms condGaussian_limit
end KineticRiesz.Pro.T8
