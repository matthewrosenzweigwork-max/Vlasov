module

public import KineticRiesz.Ext.KRField.Plane
public import KineticRiesz.Ext.KRField.CLT
public import KineticRiesz.Impl.LaneE.CriterionPathErr
public import KineticRiesz.Impl.LaneE.CriterionNormalization
public import KineticRiesz.Impl.LaneE.CriterionStop
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Differentiating Fourier coefficients of surviving trajectories, including
the derivative of the deterministic subtraction on the closed time interval. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {s CK : ℝ}
  {w f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem plane_cont_joint_local :
    Continuous (fun p : PhaseE d × Phase d => plane p.1 p.2) := by
  unfold plane
  fun_prop

theorem planeDeriv_cont_joint_local :
    Continuous (fun p : PhaseE d × Phase d × Phase d => planeDeriv p.1 p.2.1 p.2.2) := by
  simp only [planeDeriv_apply,plane]
  fun_prop


theorem coefDeriv_measurable
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (N : ℕ) :
    Measurable (fun p : ℝ × Config d N × PhaseE d =>
      coefDeriv K (f (clampT T p.1)) p.2.2 p.2.1) := by
  haveI := densMeas_isProbabilityMeasure' hf.1
  obtain ⟨B,hBF⟩ := Impl.LaneE.Criterion.force_bounds hd hs hK2 hKb hr hw T.2 hsol
  have hc : Continuous (fun p : ℝ × Pos d => vlasovForce K (f (clampT T p.1)) p.2) := by
    have h := Impl.LaneE.Criterion.continuous_force hd hs hK2 hKb hr hw T.2 hsol
    have hp : Continuous fun p : ℝ × Pos d => ((clampT T p.1 : ℝ), p.2) :=
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
    have hh := h.comp hp
    refine hh.congr fun p => ?_
    simp only [Function.comp_apply]
    exact congrArg (fun u => vlasovForce K (f u) p.2)
      (Impl.LaneE.Criterion.clampT_of_mem (clampT T p.1).2)
  have hΦ := LaneA.charFlow_jointContinuousOn (fun t ht => (hBF t ht).2)
    hsol.flow_zero hsol.flow_ode
  let Y (r : (ℝ × Config d N × PhaseE d) × Phase d) := Φ (clampT T r.1.1) r.2
  have hy : Continuous Y := by
    refine hΦ.comp_continuous (f := fun r : (ℝ × Config d N × PhaseE d) × Phase d =>
      ((clampT T r.1.1 : ℝ), r.2)) ?_ (fun p => ⟨(clampT T p.1.1).2,mem_univ _⟩)
    exact (continuous_subtype_val.comp (continuous_projIcc.comp
      (continuous_fst.comp continuous_fst))).prodMk continuous_snd
  let W := fun p : (ℝ × Config d N × PhaseE d) => fun z : Phase d =>
    planeDeriv p.2.2 (Y (p,z)) ((Y (p,z)).2, vlasovForce K (f (clampT T p.1)) (Y (p,z)).1)
  have hW : Continuous (Function.uncurry W) :=
    (planeDeriv_cont_joint_local (d := d)).comp
      (f := fun r : (ℝ × Config d N × PhaseE d) × Phase d => (r.1.2.2,Y r,(Y r).2,vlasovForce K (f (clampT T r.1.1)) (Y r).1))
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
      (hy.prodMk (hy.snd.prodMk (hc.comp ((continuous_fst.comp continuous_fst).prodMk hy.fst)))))
  have he (p : (ℝ × Config d N × PhaseE d)) :
      (∫ y, planeDeriv p.2.2 y (y.2, vlasovForce K (f (clampT T p.1)) y.1)
        ∂densMeas (f (clampT T p.1))) = ∫ z, W p z ∂densMeas f₀ := by
    have ht := (clampT T p.1).2
    have hp : (densMeas f₀).map (Φ (clampT T p.1)) = densMeas (f (clampT T p.1)) :=
      hsol.pushforward _ ht
    have hc' : Continuous (fun y : Phase d =>
        planeDeriv p.2.2 y (y.2, vlasovForce K (f (clampT T p.1)) y.1)) :=
      (planeDeriv_cont_joint_local (d := d)).comp
        (f := fun y : Phase d => (p.2.2,y,y.2,vlasovForce K (f (clampT T p.1)) y.1))
        (continuous_const.prodMk (continuous_id.prodMk
        (continuous_snd.prodMk ((hBF _ ht).2.continuous.comp continuous_fst))))
    rw [← hp]
    exact integral_map (hsol.flow_continuous _ ht).aemeasurable hc'.aestronglyMeasurable
  have hme : Measurable fun p : (ℝ × Config d N × PhaseE d) => ∫ z, W p z ∂densMeas f₀ :=
    hW.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hK : Measurable (newtonField (N := N) K) :=
    Impl.LaneE.Criterion.measurable_pairField _ hK2
  simp only [coefDeriv, he]
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => Measurable.sub ?_ hme)
  exact (planeDeriv_cont_joint_local (d := d)).measurable.comp
    (f := fun p : (ℝ × Config d N × PhaseE d) => (p.2.2,p.2.1 i,newtonField K p.2.1 i))
    ((measurable_snd.comp measurable_snd).prodMk
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply i).comp (hK.comp (measurable_fst.comp measurable_snd)))))

#print axioms coefDeriv_measurable
end KineticRiesz.Pro.Fluct
