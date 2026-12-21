module
public import KineticRiesz.Ext.KRTag.DevN
public import KineticRiesz.Ext.KRTag.ImpulseCont
public import KineticRiesz.Ext.KRTight.PositionFinite
public import KineticRiesz.Ext.KRTag.Observe
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d N m : ℕ} {T : ℝ≥0} {K : Pos d → Pos d}
    {f : ℝ → Phase d → ℝ} {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
local notation "I" => Icc (0:ℝ) T

def feedback (K : Pos d → Pos d) (f : ℝ → Phase d → ℝ)
    (Zf : I → I → Phase d → Phase d) (Z : Config d N) (i : Fin N) (u : ℝ) : Pos d :=
  open Classical in
  if SurvivesUniquelyOn (newtonField K) T Z then
    Real.sqrt N • (vlasovForce K (f (clampT T u))
      (particlePath (newtonField K) T Z (clampT T u) i).1 -
      vlasovForce K (f (clampT T u)) (Zf (clampT T u) ⟨0,le_rfl,T.2⟩ (Z i)).1)
  else 0

variable (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    (hf : Continuous (fun p : ℝ × Pos d => vlasovForce K (f (clampT T p.1)) p.2))
    (hc : Continuous fun p : Icc (0:ℝ) T × Icc (0:ℝ) T × Phase d => Zf p.1 p.2.1 p.2.2)

include hc hf in
theorem feedback_cont (Z : Config d N) (i : Fin N) : Continuous (feedback K f Zf Z i) := by
  classical
  have hcl : Continuous (clampT T) := continuous_projIcc (h := T.2)
  unfold feedback
  by_cases hs : SurvivesUniquelyOn (newtonField K) T Z
  · simp only [ite_eq_left hs,particlePath,dite_eq_left hs]
    have h := continuousOn_iff_continuous_domRestrict.mp
      (KineticRiesz.Impl.LaneE.Criterion.IsCFSolution.continuousOn hs.choose_spec.1)
    have hv : Continuous fun t => Zf t ⟨0,le_rfl,T.2⟩ (Z i) :=
      hc.comp (continuous_id.prodMk (continuous_const (y := ((⟨0,le_rfl,T.2⟩ : I),Z i))))
    have h1 := (continuous_apply i).comp (h.comp hcl)
    exact ((hf.comp (continuous_id.prodMk h1.fst)).sub
      (hf.comp (continuous_id.prodMk (hv.comp hcl).fst))).const_smul (Real.sqrt N)
  · simp only [ite_eq_right hs]
    exact continuous_const

include hZ hf in
theorem feedback_increment (hK : ContinuousOn K {0}ᶜ) (Z : Config d N) (i : Fin N)
    (t : I) :
    (coordPath K hc Prod.snd continuous_snd Z i - JPath K K f T Z i) t =
      ∫ u in (0:ℝ)..t, feedback K f Zf Z i u := by
  classical
  rw [ContinuousMap.sub_apply,JPath_apply hK hf]
  by_cases hs : SurvivesUniquelyOn (newtonField K) T Z
  swap
  · simp [coordPath,J,feedback,hs]
  let s : I := ⟨0,le_rfl,T.2⟩
  let X := fun u : ℝ => hs.choose u i
  let Y := fun u : ℝ => Zf (clampT T u) s (Z i)
  let g := fun u => Real.sqrt N • ((X u).2 - (Y u).2)
  let F := fun u => centeredForce K K f T Z i u + feedback K f Zf Z i u
  have hd (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt g (F u) I u := by
    have hcl : clampT T u = ⟨u,hu⟩ := projIcc_of_mem T.2 hu
    have h1 := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt u
      (hasDerivWithinAt_pi.mp (hs.choose_spec.1.2.2 u hu) i)
    have h2 := (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt u
      ((hZ s (Z i)).2 ⟨u,hu⟩)
    have he : F u = Real.sqrt N • ((newtonField K (hs.choose u) i).2 -
        vlasovForce K (f u) (Zf ⟨u,hu⟩ s (Z i)).1) := by
      simp only [F,centeredForce,feedback,particlePath,dite_eq_left hs,ite_eq_left hs,hcl,s]
      rw [← smul_add,sub_add_sub_cancel]
    rw [he]
    exact (h1.sub h2).const_smul (Real.sqrt N)
  have hg : ContinuousOn g I := fun u hu => (hd u hu).continuousWithinAt
  have hq := feedback_cont hf hc Z i
  have hj := continuous_centeredForce hK hf hs i
  have hi := (hj.add hq).intervalIntegrable (μ := volume) 0 (t:ℝ)
  have hsub : Icc (0:ℝ) t.val ⊆ I := Icc_subset_Icc_right t.2.2
  have hft : (∫ u in (0:ℝ)..t, F u) = g t - g 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.2.1
      (hg.mono hsub) ?_ hi
    intro u hu
    exact ((hd u (hsub ⟨hu.1.le,hu.2.le⟩)).hasDerivAt
      (Icc_mem_nhds hu.1 (hu.2.trans_le t.2.2))).hasDerivWithinAt
  have h0 : g 0 = 0 := by
    have hxy : X 0 = Y 0 := by
      unfold X Y
      rw [hs.choose_spec.1.1,show clampT T 0 = s from projIcc_val T.2 s,(hZ s (Z i)).1]
    unfold g
    rw [hxy,sub_self,smul_zero]
  have he : g t = coordPath K hc Prod.snd continuous_snd Z i t := by
    unfold g X Y
    rw [show clampT T t = t from projIcc_val T.2 t]
    simp only [coordPath,ContinuousMap.coe_mk,ite_eq_left hs,particlePath,dite_eq_left hs,s]
  unfold F at hft
  rw [intervalIntegral.integral_add (hj.intervalIntegrable _ _) (hq.intervalIntegrable _ _),
    he,h0,sub_zero] at hft
  rw [J,ite_eq_left hs,← hft,add_sub_cancel_left]

#print axioms feedback_increment
end KineticRiesz.Pro.Tagged
