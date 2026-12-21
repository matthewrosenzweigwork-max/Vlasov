module
public import KineticRiesz.Ext.KRTag.Velocity
public import KineticRiesz.LaneE.FlowCont
public import KineticRiesz.Impl.LaneE.CriterionPathErr
public import KineticRiesz.Impl.LaneA.ForceC1

/-! The actual operator coefficient in the tagged identity. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

def tagCoeff (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d)
    (z : Phase d) (u : ℝ) : Pos d →L[ℝ] Pos d :=
  fderiv ℝ (vlasovForce K (f (clampT T u))) (Zf (clampT T u) ⟨0,le_rfl,T.2⟩ z).1

theorem tagCoeff_bounds (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) :
    Measurable (Function.uncurry (tagCoeff K f Zf)) ∧
    ∃ L : ℝ, ∀ z t, ‖tagCoeff K f Zf z t‖ ≤ L := by
  constructor
  · have hc := KineticRiesz.Impl.LaneE.Criterion.continuous_force hd hs hK2 hKb hr hw T.2 hsol
    have hcl : Continuous (clampT T) := continuous_projIcc (h := T.2)
    have hv : Continuous (Function.uncurry (fun r : ℝ => vlasovForce K (f (clampT T r)))) := by
      have hmap : Continuous fun p : ℝ × Pos d => ((clampT T p.1 : ℝ),p.2) := (((continuous_subtype_val.comp hcl).comp continuous_fst).prodMk
        continuous_snd)
      have hh := hc.comp hmap
      refine hh.congr (fun p => ?_)
      exact congrArg (fun r => vlasovForce K (f r) p.2)
        (KineticRiesz.Impl.LaneE.Criterion.clampT_of_mem (clampT T p.1).2)
    have hz := LaneE.linBackward_flow_continuous hd hK2 hs hKb hr hw hf hT hsol hZ
    have hx : Continuous fun p : Phase d × ℝ =>
        (Zf (clampT T p.2) ⟨0,le_rfl,T.2⟩ p.1).1 :=
      (hz.comp ((hcl.comp continuous_snd).prodMk
        ((continuous_const (y := (⟨0,le_rfl,T.2⟩ : Icc (0:ℝ) T))).prodMk continuous_fst))).fst
    exact (measurable_fderiv_with_param ℝ hv).comp (measurable_snd.prodMk hx.measurable)
  · obtain ⟨L,hL⟩ := KineticRiesz.Impl.LaneA.ForceC1.forceC1 hd hK2 hs hKb hr hw hsol
    exact ⟨L,fun z t => ((hL (clampT T t) (clampT T t).2).2.1 _).2⟩

#print axioms tagCoeff_bounds
end KineticRiesz.Pro.Tagged
