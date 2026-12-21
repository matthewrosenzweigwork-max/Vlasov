module
public import KineticRiesz.Ext.KRIBP.Chain
public import KineticRiesz.Ext.KRFluct.Param
public import KineticRiesz.Impl.LaneE.CriterionPathErr
public import KineticRiesz.Frozen.Shared.newtonField
public import KineticRiesz.Frozen.Shared.SurvivesUniquelyOn

/-! The chain rule along each label on the survival event. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Interval
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

theorem particle_chain {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun a => f a) Zf)
    (t : Icc (0:ℝ) T) (g : Phase d → ℝ) (G : Icc (0:ℝ) t → Phase d → ℝ)
    (hG : BackwardSolves K T (fun a => f a) Zf t g G)
    {N : ℕ} {Z : Config d N} (hsurv : SurvivesUniquelyOn (newtonField K) T Z) (i : Fin N) :
    let u : ℝ → Config d N := hsurv.choose
    let E (a : ℝ) := (newtonField K (u a) i).2 - vlasovForce K (f a) (u a i).1
    IntervalIntegrable (fun a => fderiv ℝ (G (clampSub t a)) (u a i) (0,E a) -
      linSource K (f a) (G (clampSub t a)) (u a i)) volume 0 t ∧
    g (u t i) - G ⟨0,le_rfl,t.2.1⟩ (u 0 i) =
      ∫ a in (0:ℝ)..t, fderiv ℝ (G (clampSub t a)) (u a i) (0,E a) -
        linSource K (f a) (G (clampSub t a)) (u a i) := by
  intro u E
  have hu : IsCFSolution (newtonField K) T Z u := hsurv.choose_spec.1
  have ht : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right t.2.2
  have huc (j : Fin N) : ContinuousOn (fun a => u a j) (Icc (0:ℝ) t) :=
    fun a ha => ((hasDerivWithinAt_pi.1 (hu.2.2 a (ht ha)) j).mono ht).continuousWithinAt
  have hnew : ContinuousOn (fun a => (newtonField K (u a) i).2) (Icc (0:ℝ) t) := by
    let A (j : Fin N) (a : ℝ) := K ((u a i).1 - (u a j).1)
    have hc : ContinuousOn (fun a => ∑ j ∈ Finset.univ.filter (· ≠ i), A j a) (Icc (0:ℝ) t) := by
      refine continuousOn_finsetSum _ fun j hj => ?_
      refine hK2.continuousOn.comp ((huc i).fst.sub (huc j).fst) ?_
      intro a ha
      exact sub_ne_zero.mpr (hu.2.1 a (ht ha) i j (Ne.symm (Finset.mem_filter.mp hj).2))
    exact (continuousOn_const (c := ((N:ℝ)-1)⁻¹)).smul hc
  have hvl : ContinuousOn (fun a => vlasovForce K (f a) (u a i).1) (Icc (0:ℝ) t) := by
    have hc := KineticRiesz.Impl.LaneE.Criterion.continuous_force hd hs hK2 hKb hr hw T.2 hsol
    refine (hc.comp_continuousOn (continuousOn_id.prodMk (huc i).fst)).congr ?_
    intro a ha
    simp only [Function.comp_apply,id_eq]
    exact congrArg (fun r => vlasovForce K (f r) (u a i).1)
      (KineticRiesz.Impl.LaneE.Criterion.clampT_of_mem (ht ha)).symm
  refine backward_chain hd hK2 hs hKb hr hw hf hT hsol hZ t g G hG
    (meas_source hd hK2 hs hKb hr hw hf hsol hG) (fun a => u a i) E (hnew.sub hvl) ?_
  intro a ha
  have he : vlasovForce K (f a) (u a i).1 + E a = (newtonField K (u a) i).2 := by
    unfold E
    abel
  rw [he]
  exact (hasDerivWithinAt_pi.1 (hu.2.2 a (ht ha)) i).mono ht

#check particle_chain
#print axioms particle_chain
end KineticRiesz.Pro.Fluct
