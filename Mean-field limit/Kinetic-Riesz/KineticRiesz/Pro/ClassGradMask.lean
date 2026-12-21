module
public import KineticRiesz.Pro.ClassForceSingle
public import KineticRiesz.Pro.ClassGradCenter
/-! Measurable representative agreeing throughout the positivity set. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class.Triple
open KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.LaneF KineticRiesz.Impl.LaneP.LemEst
variable {d : ℕ}
lemma deriv_mask {Ω : Type*} [MeasurableSpace Ω] (g : Ω → Pos d → ℝ) (v : Ω → Pos d)
    (hm : ∀ r : Pos d, Measurable (fun ω => g ω (v ω + r))) {S : Set Ω} (hs : MeasurableSet S)
    (hd : ∀ ω ∈ S, DifferentiableAt ℝ (g ω) (v ω)) :
    Measurable (S.indicator (fun ω => fderiv ℝ (g ω) (v ω))) := by
  classical
  let Q : ℕ → Ω → Pos d →L[ℝ] ℝ := fun m ω => ∑ k : Fin d,
    (((m : ℝ) + 1) * (g ω (v ω + (1 / ((m : ℝ) + 1)) • EuclideanSpace.single k (1 : ℝ)) -
      g ω (v ω))) • (EuclideanSpace.proj k : Pos d →L[ℝ] ℝ)
  have hm0 : Measurable (fun ω => g ω (v ω)) := by simpa using hm 0
  have hq (n) : Measurable (S.indicator (Q n)) := by
    apply Measurable.indicator _ hs
    unfold Q
    exact Finset.measurable_fun_sum _ fun k _ =>
      (measurable_const.mul ((hm _).sub hm0)).smul measurable_const
  refine measurable_of_tendsto_metrizable hq (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases hw : ω ∈ S
  · simp only [Set.indicator_of_mem hw]
    rw [clm_eq_sum_proj (fderiv ℝ (g ω) (v ω))]
    unfold Q
    exact tendsto_finsetSum _ (fun k _ => (tendsto_quot (hd ω hw) k).smul_const _)
  · simp only [Set.indicator_of_notMem hw]
    exact tendsto_const_nhds

def mask (f g : Phase d → ℝ) (L : Phase d → Phase d → Pos d →L[ℝ] ℝ) (x y : Phase d) :=
  {p : Phase d × Phase d | 0 < f p.1 ∧ 0 < g p.2}.indicator (Function.uncurry L) (x,y)

lemma mask_eq {f g : Phase d → ℝ} {L : Phase d → Phase d → Pos d →L[ℝ] ℝ}
    {x y : Phase d} (hx : 0 < f x) (hy : 0 < g y) : mask f g L x y = L x y := by
  unfold mask
  exact Set.indicator_of_mem (show (x,y) ∈ {p : Phase d × Phase d | 0 < f p.1 ∧ 0 < g p.2}
    from ⟨hx,hy⟩) _

lemma mask_meas {f g : Phase d → ℝ} {U : Phase d → Phase d → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hu : Measurable (Function.uncurry U))
    (hd : ∀ x y, 0 < f x → 0 < g y → DifferentiableAt ℝ (fun v => U (x.1,v) y) x.2) :
    Measurable (Function.uncurry (mask f g (fun x y =>
      fderiv ℝ (fun v => U (x.1,v) y) x.2))) := by
  refine deriv_mask (fun p : Phase d × Phase d => fun v => U (p.1.1,v) p.2) (fun p => p.1.2) ?_
    (S := {p : Phase d × Phase d | 0 < f p.1 ∧ 0 < g p.2}) ?_ (fun p h => hd _ _ h.1 h.2)
  · exact fun r => hu.comp (show Measurable (fun p : Phase d × Phase d => ((p.1.1,p.1.2+r),p.2))
      by fun_prop)
  · exact (measurableSet_lt measurable_const (hf.comp measurable_fst)).inter
      (measurableSet_lt measurable_const (hg.comp measurable_snd))

#print axioms mask_meas
end KineticRiesz.Pro.Class.Triple
