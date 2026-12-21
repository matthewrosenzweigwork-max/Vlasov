module
public import KineticRiesz.Ext.KRTag.ImpulseCont
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d N : ℕ} {T : ℝ≥0} {K Kt : Pos d → Pos d}
    {w f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {Z : Config d N}
local notation "I" => Icc (0:ℝ) T

open KineticRiesz.Impl.LaneE.Criterion (measurable_particlePath survivesUniquelyOn_iff)
variable {s CK : ℝ}

theorem measurable_centeredForce (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (ht : ContinuousOn Kt {0}ᶜ)
    (hc : Continuous (fun p : ℝ × Pos d => vlasovForce Kt (f (clampT T p.1)) p.2))
    (i : Fin N) :
    Measurable (fun p : Config d N × ℝ => centeredForce K Kt f T p.1 i p.2) := by
  classical
  let X (Z : Config d N) : C(I, Config d N) := {
    toFun := particlePath (newtonField K) T Z
    continuous_toFun := by
      by_cases h : SurvivesUniquelyOn (newtonField K) T Z
      · unfold particlePath
        rw [dite_eq_left h]
        exact continuousOn_iff_continuous_domRestrict.mp
          (KineticRiesz.Impl.LaneE.Criterion.IsCFSolution.continuousOn h.choose_spec.1)
      · unfold particlePath
        rw [dite_eq_right h]
        exact continuous_const
  }
  have hX : Measurable X := by
    rw [ContinuousMap.measurable_iff_eval]
    exact (measurable_particlePath ((N:ℝ)-1)⁻¹ hK2 hKb hs T.2).2
  have he : Continuous fun p : C(I,Config d N) × ℝ => p.1 (clampT T p.2) :=
    continuous_fst.eval ((show Continuous (clampT T) from continuous_projIcc (h := T.2)).comp
      continuous_snd)
  have hm := he.measurable.comp ((hX.comp (measurable_fst (β := ℝ))).prodMk measurable_snd)
  let Y : Config d N × ℝ → Config d N := fun p => X p.1 (clampT T p.2)
  have hp (j : Fin N) : Measurable fun p => (Y p j).1 :=
    ((measurable_pi_apply j).comp hm).fst
  have hKt := measurable_of_continuousOn_compl_singleton 0 ht
  have hn : Measurable fun p => (newtonField Kt (Y p) i).2 := by
    simp only [newtonField,pairField]
    exact (Finset.measurable_sum _ (fun j _ =>
      hKt.comp ((hp i).sub (hp j)))).const_smul (((N:ℝ)-1)⁻¹)
  exact (hn.sub (hc.measurable.comp (measurable_snd.prodMk (hp i)))).const_smul (Real.sqrt N)

theorem measurable_JPath (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (ht : ContinuousOn Kt {0}ᶜ)
    (hc : Continuous (fun p : ℝ × Pos d => vlasovForce Kt (f (clampT T p.1)) p.2))
    (i : Fin N) : Measurable (fun Z : Config d N => JPath K Kt f T Z i) := by
  classical
  have hS : MeasurableSet {Z : Config d N | SurvivesUniquelyOn (newtonField K) T Z} := by
    simp_rw [newtonField,survivesUniquelyOn_iff _ hK2 hKb hs]
    exact (measurable_particlePath ((N:ℝ)-1)⁻¹ hK2 hKb hs T.2).1
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  simp_rw [JPath_apply ht hc,J,intervalIntegral.integral_of_le t.2.1]
  exact Measurable.ite hS
    ((measurable_centeredForce hK2 hKb hs ht hc i).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) t.val))).measurable measurable_const

theorem measurable_JN (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (ht : ContinuousOn Kt {0}ᶜ)
    (hc : Continuous (fun p : ℝ × Pos d => vlasovForce Kt (f (clampT T p.1)) p.2))
    {m : ℕ} (tν : Fin m → ℝ) (i : Fin N) :
    Measurable (fun Z : Config d N => JN K Kt f T tν Z i) := by
  have h : Continuous fun v : C(I,Pos d) => ((0,velRecord tν v) : TagSpace d T m) :=
    continuous_const.prodMk (velRecord_cont tν)
  exact (h.measurable.comp (measurable_JPath hK2 hKb hs ht hc i)).snd

#print axioms measurable_JN
end KineticRiesz.Pro.Tagged
