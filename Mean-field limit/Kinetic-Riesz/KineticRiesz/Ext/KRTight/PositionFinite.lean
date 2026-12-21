module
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


private theorem position_increment {z : ℝ → Phase d} {F : ℝ → Pos d}
    (hz : ∀ u ∈ Icc (0:ℝ) T, HasDerivWithinAt z ((z u).2,F u) (Icc (0:ℝ) T) u)
    (t : Icc (0:ℝ) T) :
    IntervalIntegrable (fun u => (z u).2) volume 0 t ∧
    (∫ u in (0:ℝ)..t, (z u).2) = (z t).1 - (z 0).1 := by
  have hc : ContinuousOn z (Icc (0:ℝ) T) := fun u h => (hz u h).continuousWithinAt
  have hs : Icc (0:ℝ) t.val ⊆ Icc 0 (T:ℝ) := Icc_subset_Icc_right t.2.2
  have hi : IntervalIntegrable (fun u => (z u).2) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le t.2.1]
    exact hc.snd.mono hs
  refine ⟨hi,intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.2.1
    (hc.fst.mono hs) ?_ hi⟩
  intro u hu
  have h := (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).hasFDerivAt.comp_hasDerivWithinAt u
    (hz u (hs ⟨hu.1.le,hu.2.le⟩))
  exact (h.hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le t.2.2))).hasDerivWithinAt

theorem tag_position_finite (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf)
    (Z : Config d N) (i : Fin N) (a : TagSpace d T m)
    (ha : ∀ t : Icc (0:ℝ) T, a.1 t =
      open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
        Real.sqrt N • ((particlePath (newtonField K) T Z t i).1 -
          (Zf t ⟨0, le_rfl, T.2⟩ (Z i)).1) else 0)
    (hb : (a.2.1 : ℝ → Pos d) =ᵐ[volume.restrict (Icc (0:ℝ) T)]
      fun u => open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
        Real.sqrt N • ((particlePath (newtonField K) T Z (clampT T u) i).2 -
          (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z i)).2) else 0)
    (t : Icc (0:ℝ) T) :
    a.1 t = ∫ u in (0:ℝ)..t, (a.2.1 : ℝ → Pos d) u := by
  classical
  have hsub : Ioc (0:ℝ) t.val ⊆ Icc 0 (T:ℝ) := fun _ h => ⟨h.1.le,h.2.trans t.2.2⟩
  rw [ha,intervalIntegral.integral_of_le t.2.1,
    integral_congr_ae (hb.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))]
  by_cases hS : SurvivesUniquelyOn (newtonField K) T Z
  · let s : Icc (0:ℝ) T := ⟨0,le_rfl,T.2⟩
    let z := fun u => hS.choose u i
    let x := fun u => Zf (clampT T u) s (Z i)
    have hcl (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) : clampT T u = ⟨u,hu⟩ :=
      projIcc_of_mem T.2 hu
    have hx (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) : HasDerivWithinAt x
        ((x u).2, vlasovForce K (f u) (x u).1) (Icc (0:ℝ) T) u := by
      have h := (hZ s (Z i)).2 ⟨u,hu⟩
      dsimp only [x]
      rw [hcl u hu]
      exact h
    have hz (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) : HasDerivWithinAt z
        ((z u).2, (newtonField K (hS.choose u) i).2) (Icc (0:ℝ) T) u :=
      hasDerivWithinAt_pi.mp (hS.choose_spec.1.2.2 u hu) i
    obtain ⟨hzi,hze⟩ := position_increment hz t
    obtain ⟨hxi,hxe⟩ := position_increment hx t
    have h0 : z 0 = x 0 := by
      change hS.choose 0 i = Zf (clampT T 0) s (Z i)
      rw [hS.choose_spec.1.1,hcl _ s.2]
      exact (hZ s (Z i)).1.symm
    have hte : x t = Zf t s (Z i) := by unfold x; rw [hcl _ t.2]
    simp only [ite_eq_left hS, particlePath, dite_eq_left hS]
    have he : (fun u => Real.sqrt N • ((hS.choose (clampT T u) i).2 - (x u).2)) =ᵐ[
        volume.restrict (Ioc (0:ℝ) t.val)] fun u => Real.sqrt N • ((z u).2 - (x u).2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [hcl u (hsub hu)]
    rw [integral_congr_ae he,← intervalIntegral.integral_of_le t.2.1,
      intervalIntegral.integral_smul, intervalIntegral.integral_sub hzi hxi,hze,hxe,h0,hte,
      sub_sub_sub_cancel_right]
  · simp [hS]

#print axioms tag_position_finite
end KineticRiesz.Pro.Fluct
