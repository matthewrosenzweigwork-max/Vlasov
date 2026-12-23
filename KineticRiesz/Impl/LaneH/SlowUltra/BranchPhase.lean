module
public import KineticRiesz.Impl.LaneH.SlowUltra.ContinuumEntropy
public import KineticRiesz.Impl.LaneH.SlowUltra.GavgStage
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyFinite

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.Impl.LaneD
open KineticRiesz.Impl.LaneH
open scoped ENNReal ContDiff BoundedContinuousFunction
variable {d : ℕ}

def branchPhase (hd : 2 ≤ d) (b : Bool) : Phase d ≃ᵐ Phase d :=
  if b then (phaseIso (swapIso hd)).toHomeomorph.toMeasurableEquiv else MeasurableEquiv.refl _

def branchTime (h : ℝ) (b : Bool) : ℝ := if b then h else -h

theorem branchPhase_apply (hd : 2 ≤ d) (b : Bool) (z : Phase d) :
    branchPhase hd b z = zBr hd b z := by
  cases b
  · rfl
  · exact Prod.ext (swapIso_apply hd z.1) (swapIso_apply hd z.2)

theorem branchPhase_symm (hd : 2 ≤ d) (b : Bool) : (branchPhase hd b).symm = branchPhase hd b := by
  apply MeasurableEquiv.ext
  funext z
  have hi (z : Phase d) : branchPhase hd b (branchPhase hd b z) = z := by
    cases b
    · rfl
    · simp only [branchPhase_apply,zBr,ite_true]
      exact Prod.ext ((swapFirstTwo_isometry hd).2.2.1 z.1) ((swapFirstTwo_isometry hd).2.2.1 z.2)
  rw [← hi ((branchPhase hd b).symm z),(branchPhase hd b).apply_symm_apply]

theorem branchPhase_mp (hd : 2 ≤ d) (b : Bool) :
    MeasurePreserving (branchPhase hd b) volume volume := by
  cases b
  · exact MeasurePreserving.id _
  · change MeasurePreserving (phaseIso (swapIso hd)) volume volume
    exact (swapIso hd).measurePreserving.prod (swapIso hd).measurePreserving

theorem branchPhase_continuous (hd : 2 ≤ d) (b : Bool) :
    Continuous (branchPhase hd b) := by
  cases b
  · exact continuous_id
  · exact (phaseIso (swapIso hd)).continuous

theorem branchPhase_densMeas (hd : 2 ≤ d) (b : Bool) {q : Phase d → ℝ} (hqm : Measurable q) :
    (densMeas q).map (branchPhase hd b) = densMeas (q ∘ branchPhase hd b) := by
  unfold densMeas
  rw [map_withDensity_equiv (branchPhase hd b) (branchPhase_mp hd b) hqm.ennreal_ofReal,branchPhase_symm]
  rfl

theorem branchPhase_log_integral (hd : 2 ≤ d) (b : Bool) {q : Phase d → ℝ} (hqm : Measurable q) :
    (∫ z, Real.log ((q ∘ branchPhase hd b) z) ∂densMeas (q ∘ branchPhase hd b)) =
      ∫ z, Real.log (q z) ∂densMeas q := by
  let S := branchPhase hd b
  have hS (z : Phase d) : S (S z) = z := by
    have he := S.symm_apply_apply z
    unfold S at he
    rw [branchPhase_symm] at he
    exact he
  rw [← branchPhase_densMeas hd b hqm, integral_map (μ := densMeas q)
    (branchPhase_mp hd b).measurable.aemeasurable
    ((hqm.comp (branchPhase_mp hd b).measurable).log.aestronglyMeasurable)]
  change (∫ z, Real.log (q (S (S z))) ∂densMeas q) = _
  simp only [hS]

theorem branchPhase_density_prob (hd : 2 ≤ d) (b : Bool) {q : Phase d → ℝ}
    (hq : IsProbDensity q) (_hqm : Measurable q) : IsProbDensity (q ∘ branchPhase hd b) := by
  refine ⟨fun z => hq.1 _,?_⟩
  have hS := branchPhase_mp hd b
  refine ⟨(hS.integrable_comp_emb (branchPhase hd b).measurableEmbedding).2 hq.2.1,?_⟩
  change (∫ z, q (branchPhase hd b z)) = 1
  rw [hS.integral_comp (branchPhase hd b).measurableEmbedding q]
  exact hq.2.2

theorem branch_density_eq {Ω : Type*} (hd : 2 ≤ d) (sol : Ω → ℝ → Phase d → ℝ) (h : ℝ)
    (w : Ω) (b : Bool) : gBr hd sol h (w,b) = sol w (branchTime h b) ∘ branchPhase hd b := by
  funext z
  rw [Function.comp_apply,branchPhase_apply]
  cases b <;> rfl


end KineticRiesz.Impl.LaneH.SlowUltra
