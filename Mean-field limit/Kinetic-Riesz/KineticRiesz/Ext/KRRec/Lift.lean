module
public import KineticRiesz.Ext.KRRec.Positive
public import KineticRiesz.Impl.LaneG.FailFlowLocal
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
variable {a b η R r : ℝ} {D : FailData d}
variable {B K F L U V : ℝ} {Q : Fin n → Param d} {W : Fin n → ℝ → Config d 2}
    {x : ℝ → Config d (2*n)}
    {X : (Fin n → Param d) → Config d (2*n)}
    {j : ℕ}


lemma ae_lower (hs : 0 < s) (hsd : s < d) (hlam : 0 < lam) (hh : 0 < h)
    {f : Phase d → ℝ} (hf : Continuous f) {β : ℝ} {A : Set (Fin n → Param d)}
    (hA : MeasurableSet A) (hm : Measurable X)
    (hx : ∀ᵐ w ∂iid D j n, w ∈ A → ∃ x : ℝ → Config d (2*n),
      IsCFSolutionIcc (odeField s lam) (-h) h (X w) x ∧
        ∀ i, β ≤ f (x (-h) i) ∧ β ≤ f (phaseMapS (srcS d) (x h i))) :
    ∀ᵐ Y ∂symmLaw (mixed D s lam h j A X), ∀ i, β ≤ f (Y i) := by
  let T : Set (Config d (2*n)) := {Y | ∀ i, β ≤ f (Y i)}
  have hT : MeasurableSet T := by
    simp only [T,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
      (hf.measurable.comp (measurable_pi_apply i))
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs,hsd⟩
  have h1 := left_mem_Icc.mpr (neg_le_self hh.le)
  have h2 := right_mem_Icc.mpr (neg_le_self hh.le)
  have hM := measurable_exactFlowAt (N:=2*n) hs' hlam hh.le h1
  have hP := (measurable_phaseMap' (N:=2*n) (srcS d)).comp
    (measurable_exactFlowAt hs' hlam hh.le h2)
  have hmix : ∀ᵐ Y ∂mixed D s lam h j A X, Y ∈ T := by
    unfold mixed endpoints mixLaw
    apply Measure.ae_smul_measure
    rw [ae_add_measure_iff]
    refine ⟨(ae_map_iff hM.aemeasurable hT).2 ((ae_map_iff hm.aemeasurable (hM hT)).2 ?_),
      (ae_map_iff hP.aemeasurable hT).2 ((ae_map_iff hm.aemeasurable (hP hT)).2 ?_)⟩
    · rw [ProbabilityTheory.cond]
      apply Measure.ae_smul_measure
      apply (ae_restrict_iff' hA).2
      filter_upwards [hx] with w hw hw'
      obtain ⟨x,hsx,h⟩ := hw hw'
      rw [exactFlowAt_eq_of_icc hs.le hh.le hsx h1]
      exact fun i => (h i).1
    · rw [ProbabilityTheory.cond]
      apply Measure.ae_smul_measure
      apply (ae_restrict_iff' hA).2
      filter_upwards [hx] with w hw hw'
      obtain ⟨x,hsx,h⟩ := hw hw'
      rw [Function.comp_apply,exactFlowAt_eq_of_icc hs.le hh.le hsx h2]
      exact fun i => (h i).2
  have hm0 : mixed D s lam h j A X Tᶜ = 0 := ae_iff.mp hmix
  rw [ae_iff]
  change symmLaw (mixed D s lam h j A X) Tᶜ = 0
  rw [symmLaw_apply _ hT.compl]
  have hp : ∀ σ : Equiv.Perm (Fin (2*n)), (fun Y : Config d (2*n) => Y ∘ σ) ⁻¹' Tᶜ = Tᶜ := by
    intro σ
    ext Y
    simp only [mem_preimage, mem_compl_iff, T, mem_ofPred_eq, Function.comp_apply]
    constructor
    · intro h hZ; exact h fun i => hZ (σ i)
    · intro h hZ; exact h fun i => by simpa using hZ (σ.symm i)
  simp only [hp,hm0,Finset.sum_const_zero,mul_zero]

end KineticRiesz.Pro.Round.Recovery

