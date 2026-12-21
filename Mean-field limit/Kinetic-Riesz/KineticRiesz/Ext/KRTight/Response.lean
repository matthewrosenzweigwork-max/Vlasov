module
public import KineticRiesz.Impl.LaneA.CharFlow
public import KineticRiesz.Impl.LaneA.ForceC1
public import KineticRiesz.Impl.LaneE.CriterionPathErr
public import KineticRiesz.Frozen.LaneE.BorelSpaceTagSpace
public import KineticRiesz.Frozen.LaneE.SecondCountableTagSpace
public import KineticRiesz.Frozen.LaneE.StarDist
public import KineticRiesz.Frozen.LaneE.ClampT
public import KineticRiesz.LaneE.FlowCont
public import KineticRiesz.Impl.LaneE.CriterionMeas
public import KineticRiesz.Ext.KRTight.Permutation
public import Mathlib.MeasureTheory.Measure.Portmanteau

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d k m N : ℕ} {T : ℝ≥0} {K : Pos d → Pos d}
  {f : ℝ → Phase d → ℝ} {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

open KineticRiesz.LaneA
theorem tag_response_integrable (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    {w f₀ : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    (z : Phase d) (a : C(Icc (0:ℝ) T,Pos d)) :
    IntervalIntegrable (fun u =>
      fderiv ℝ (vlasovForce K (f (clampT T u)))
        (Zf (clampT T u) ⟨0,le_rfl,T.2⟩ z).1 (a (clampT T u))) volume 0 T := by
  let s₀ : Icc (0:ℝ) T := ⟨0,le_rfl,T.2⟩
  let X := fun u : ℝ => (Zf (clampT T u) s₀ z).1
  have hcl : Continuous (clampT T) := continuous_projIcc (h := T.2)
  have hc : Continuous (fun u => Zf u s₀ z) := by
    have hc' : ContinuousOn (fun u => Zf (clampT T u) s₀ z) (Icc (0:ℝ) T) :=
      fun u hu => ((hZ s₀ z).2 ⟨u,hu⟩).continuousWithinAt
    have hEq : (fun u : Icc (0:ℝ) T => Zf (clampT T u) s₀ z) = fun u => Zf u s₀ z := by
      funext u
      rw [show clampT T u = u from projIcc_of_mem T.2 u.2]
    rw [← hEq]
    exact continuousOn_iff_continuous_domRestrict.mp hc'
  have hX : Continuous X := (hc.comp hcl).fst
  obtain ⟨C,hC⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 (T := T) hd hK2 hs hKb hr hw hsol
  have hm := weightedCharSol_forceDeriv_meas
    (KineticRiesz.Impl.LaneE.Criterion.measurable_kernel hK2) hsol
    (fun t ht => (hC t ht).1.differentiable one_ne_zero) hX.measurable
  let μ := volume.restrict (Icc (0:ℝ) T)
  have hi : Integrable (fun u => fderiv ℝ (vlasovForce K (f u)) (X u) (a (clampT T u))) μ := by
    refine Integrable.of_bound ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hm.prodMk (a.continuous.comp hcl).aestronglyMeasurable))
      ((C:ℝ) * ‖a‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact ((fderiv ℝ (vlasovForce K (f u)) (X u)).le_opNorm _).trans
      (mul_le_mul ((hC u hu).2.1 (X u)).2 (a.norm_coe_le_norm _) (norm_nonneg _) C.2)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.2).2
  refine (hi.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have he : (clampT T u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem T.2 (Ioc_subset_Icc_self hu))
  rw [he]

#print axioms tag_response_integrable
end KineticRiesz.Pro.Fluct
