module
public import KineticRiesz.Ext.KRTag.Impulse
public import KineticRiesz.Ext.KRTag.Coefficient
public import KineticRiesz.Impl.LaneC.LemFieldderMean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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

theorem continuous_cut_force (hf : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (ht : Continuous Kt) {B : ℝ} (hb : ∀ x, ‖Kt x‖ ≤ B) :
    Continuous (fun p : ℝ × Pos d => vlasovForce Kt (f (clampT T p.1)) p.2) := by
  have h := KineticRiesz.Impl.LaneC.LemFieldderAux.mean_continuousOn hf hsol
    (G := fun p => Kt (p.1.1 - p.2.1))
    (ht.comp (continuous_fst.fst.sub continuous_snd.fst)) (fun p => hb _)
  have hc : Continuous (clampT T) := continuous_projIcc (h := T.2)
  have hg : Continuous fun p : ℝ × Pos d => ((clampT T p.1:ℝ),(p.2,(0:Pos d))) :=
    ((continuous_subtype_val.comp hc).comp continuous_fst).prodMk
      (continuous_snd.prodMk continuous_const)
  exact h.comp_continuous hg (fun p => ⟨(clampT T p.1).2,mem_univ _⟩)

theorem continuous_actual_force (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    Continuous (fun p : ℝ × Pos d => vlasovForce K (f (clampT T p.1)) p.2) := by
  have hc := KineticRiesz.Impl.LaneE.Criterion.continuous_force hd hs hK2 hKb hr hw T.2 hsol
  have hcl : Continuous (clampT T) := continuous_projIcc (h := T.2)
  have hv : Continuous (Function.uncurry (fun r : ℝ => vlasovForce K (f (clampT T r)))) := by
    have hmap : Continuous fun p : ℝ × Pos d => ((clampT T p.1 : ℝ),p.2) := (((continuous_subtype_val.comp hcl).comp continuous_fst).prodMk
      continuous_snd)
    have hh := hc.comp hmap
    refine hh.congr (fun p => ?_)
    exact congrArg (fun r => vlasovForce K (f r) p.2)
      (KineticRiesz.Impl.LaneE.Criterion.clampT_of_mem (clampT T p.1).2)
  exact hv

theorem continuous_centeredForce (ht : ContinuousOn Kt {0}ᶜ)
    (hc : Continuous (fun p : ℝ × Pos d => vlasovForce Kt (f (clampT T p.1)) p.2))
    (hZ : SurvivesUniquelyOn (newtonField K) T Z) (i : Fin N) :
    Continuous (centeredForce K Kt f T Z i) := by
  let X (u : ℝ) := particlePath (newtonField K) T Z (clampT T u)
  have hx (j : Fin N) : Continuous fun u => X u j := by
    have h := continuousOn_iff_continuous_domRestrict.mp
      (KineticRiesz.Impl.LaneE.Criterion.IsCFSolution.continuousOn hZ.choose_spec.1)
    simp only [X,particlePath,dite_eq_left hZ]
    exact (continuous_apply j).comp
      (h.comp (show Continuous (clampT T) from continuous_projIcc (h := T.2)))
  have hn (u : ℝ) : NoCollision (X u) := by
    simp only [X,particlePath,dite_eq_left hZ]
    exact hZ.choose_spec.1.2.1 _ (clampT T u).2
  have hm : Continuous (fun u => (newtonField Kt (X u) i).2) := by
    refine (continuous_const (y := ((N:ℝ)-1)⁻¹)).smul ?_
    refine continuous_finsetSum _ fun j hj => ?_
    exact ht.comp_continuous ((hx i).fst.sub (hx j).fst) (fun u =>
      sub_ne_zero.mpr (hn u i j (Ne.symm (Finset.mem_filter.mp hj).2)))
  exact (hm.sub (hc.comp (continuous_id.prodMk (hx i).fst))).const_smul (Real.sqrt N)

theorem continuous_J (ht : ContinuousOn Kt {0}ᶜ)
    (hc : Continuous (fun p : ℝ × Pos d => vlasovForce Kt (f (clampT T p.1)) p.2))
    (Z : Config d N) (i : Fin N) : Continuous (J K Kt f T Z i) := by
  classical
  unfold J
  by_cases hs : SurvivesUniquelyOn (newtonField K) T Z
  · simp only [ite_eq_left hs]
    exact continuous_iff_continuousAt.mpr fun t =>
      ((continuous_centeredForce ht hc hs i).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  · simp only [ite_eq_right hs]
    exact continuous_const

theorem JPath_apply (ht : ContinuousOn Kt {0}ᶜ)
    (hc : Continuous (fun p : ℝ × Pos d => vlasovForce Kt (f (clampT T p.1)) p.2))
    (Z : Config d N) (i : Fin N) (t : I) :
    JPath K Kt f T Z i t = J K Kt f T Z i t := by
  rw [JPath,dite_eq_left (continuous_J (K := K) ht hc Z i).continuousOn]
  rfl

#print axioms continuous_cut_force
#print axioms continuous_actual_force
#print axioms JPath_apply
end KineticRiesz.Pro.Tagged
