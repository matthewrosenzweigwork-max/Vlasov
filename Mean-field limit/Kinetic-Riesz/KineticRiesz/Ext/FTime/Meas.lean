module

public import KineticRiesz.Ext.KRField.Plane
public import KineticRiesz.Ext.KRField.CLT
public import KineticRiesz.Impl.LaneE.CriterionPathErr
public import KineticRiesz.Impl.LaneE.CriterionNormalization
public import KineticRiesz.Impl.LaneE.CriterionStop
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Measurability of plane coefficients on clamped times. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d N : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {s CK : ℝ}
  {w f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem ft_plane_cont_joint :
    Continuous (fun p : PhaseE d × Phase d => plane p.1 p.2) := by
  unfold plane
  fun_prop

theorem coef_measurable
    (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (N : ℕ) :
    Measurable (fun p : ℝ × Config d N × PhaseE d =>
      coef (f (clampT T p.1)) p.2.2 p.2.1) := by
  haveI := densMeas_isProbabilityMeasure' hf.1
  obtain ⟨_,hBF⟩ := Impl.LaneE.Criterion.force_bounds hd hs hK2 hKb hr hw T.2 hsol
  have hΦ := LaneA.charFlow_jointContinuousOn (fun t ht => (hBF t ht).2)
    hsol.flow_zero hsol.flow_ode
  let Y (r : (ℝ × Config d N × PhaseE d) × Phase d) := Φ (clampT T r.1.1) r.2
  have hy : Continuous Y := by
    refine hΦ.comp_continuous (f := fun r : (ℝ × Config d N × PhaseE d) × Phase d =>
      ((clampT T r.1.1 : ℝ), r.2)) ?_ (fun p => ⟨(clampT T p.1.1).2,mem_univ _⟩)
    exact (continuous_subtype_val.comp (continuous_projIcc.comp
      (continuous_fst.comp continuous_fst))).prodMk continuous_snd
  let W := fun p : (ℝ × Config d N × PhaseE d) => fun z : Phase d =>
    plane p.2.2 (Y (p,z))
  have hW : Continuous (Function.uncurry W) :=
    (ft_plane_cont_joint (d := d)).comp
      (f := fun r : (ℝ × Config d N × PhaseE d) × Phase d => (r.1.2.2,Y r))
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk hy)
  have he (p : (ℝ × Config d N × PhaseE d)) :
      (∫ y, plane p.2.2 y ∂densMeas (f (clampT T p.1))) = ∫ z, W p z ∂densMeas f₀ := by
    have ht := (clampT T p.1).2
    have hp : (densMeas f₀).map (Φ (clampT T p.1)) = densMeas (f (clampT T p.1)) :=
      hsol.pushforward _ ht
    have hc' : Continuous (plane p.2.2) := by unfold plane; fun_prop
    rw [← hp]
    exact integral_map (hsol.flow_continuous _ ht).aemeasurable hc'.aestronglyMeasurable
  have hme : Measurable fun p : (ℝ × Config d N × PhaseE d) => ∫ z, W p z ∂densMeas f₀ :=
    hW.measurable.stronglyMeasurable.integral_prod_right'.measurable
  simp only [coef, he]
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => Measurable.sub ?_ hme)
  exact (ft_plane_cont_joint (d := d)).measurable.comp
    (f := fun p : (ℝ × Config d N × PhaseE d) => (p.2.2,p.2.1 i))
    ((measurable_snd.comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))

#print axioms coef_measurable
end KineticRiesz.Pro.Fluct
