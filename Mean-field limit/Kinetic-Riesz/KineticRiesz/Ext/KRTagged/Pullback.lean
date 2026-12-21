module
public import KineticRiesz.Ext.KRTagged.Regular
public import KineticRiesz.Ext.KRTag.ImpulseCont
public import KineticRiesz.Ext.KRIBP.Particle

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped Interval NNReal ENNReal
namespace KineticRiesz.Pro.Tagged.Material
open KineticRiesz.Pro.SF KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    {L : ℝ≥0} {χ : Pos d → ℝ} {r h : ℝ}


theorem velocity_fderiv {c : Phase d → Phase d → Pos d}
    (hd : Differentiable ℝ (Function.uncurry c)) (x y : Phase d) (u v : Pos d) :
    velPairFDeriv c x y (u,v) =
      fderiv ℝ (Function.uncurry c) (x,y) ((0,u),(0,v)) := by
  let F (q : Pos d × Pos d) : Phase d × Phase d := ((x.1,q.1),(y.1,q.2))
  let L : (Pos d × Pos d) →L[ℝ] (Phase d × Phase d) :=
    ((0 : (Pos d × Pos d) →L[ℝ] Pos d).prod (.fst ℝ _ _)).prod
      ((0 : (Pos d × Pos d) →L[ℝ] Pos d).prod (.snd ℝ _ _))
  have hdF : HasFDerivAt F L (x.2,y.2) :=
    ((hasFDerivAt_const _ _).prodMk hasFDerivAt_fst).prodMk
      ((hasFDerivAt_const _ _).prodMk hasFDerivAt_snd)
  have he := ((hd (x,y)).hasFDerivAt.comp (x.2,y.2) hdF).fderiv
  exact congrArg (fun l : (Pos d × Pos d) →L[ℝ] Pos d => l (u,v)) he

theorem pullback (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ}
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun a => f a) Zf)
    {N : ℕ} {Z : Config d N} (hsurv : SurvivesOn (newtonField K) T Z)
    (i : Fin N) :
    let X := fun u => particlePath (newtonField K) T Z (clampT T u)
    let U := fun u => (newtonField K (X u) i).2 - vlasovForce K (f (clampT T u)) (X u i).1
    ContinuousOn (fun u => X u i) (Icc (0:ℝ) T) ∧
    ContinuousOn U (Icc (0:ℝ) T) ∧
    ∀ a ∈ Icc (0:ℝ) T, HasDerivWithinAt (fun b => flow Zf a b (X b i))
      ((0,U a) : Phase d) (Icc (0:ℝ) T) a := by
  intro X U
  have hS : SurvivesUniquelyOn (newtonField K) T Z :=
    (Impl.LaneE.Criterion.survivesUniquelyOn_iff ((N:ℝ)-1)⁻¹ hK2 hKb hs T Z).mpr hsurv
  have hx (j : Fin N) : Continuous fun u => X u j := by
    have h := continuousOn_iff_continuous_domRestrict.mp
      (KineticRiesz.Impl.LaneE.Criterion.IsCFSolution.continuousOn hS.choose_spec.1)
    simp only [X,particlePath,dite_eq_left hS]
    exact (continuous_apply j).comp
      (h.comp (show Continuous (clampT T) from continuous_projIcc (h := T.2)))
  have hn (u : ℝ) : NoCollision (X u) := by
    simp only [X,particlePath,dite_eq_left hS]
    exact hS.choose_spec.1.2.1 _ (clampT T u).2
  have hm : Continuous (fun u => (newtonField K (X u) i).2) := by
    refine (continuous_const (y := ((N:ℝ)-1)⁻¹)).smul ?_
    refine continuous_finsetSum _ fun j hj => ?_
    exact hK2.continuousOn.comp_continuous ((hx i).fst.sub (hx j).fst) (fun u =>
      sub_ne_zero.mpr (hn u i j (Ne.symm (Finset.mem_filter.mp hj).2)))
  have hU : Continuous U := hm.sub ((continuous_actual_force hd hK2 hs hKb hr hw hsol).comp (continuous_id.prodMk (hx i).fst))
  obtain ⟨L,_,hL,_⟩ := LaneA.weightedCharSol_force_lip_bdd hd hK2 hKb
    (by linarith only [LaneA.one_add_lt_of_eqRange hr]) hw hsol
  have hv : ∀ a ∈ Icc (0:ℝ) T, LipschitzWith (max 1 L) (phaseFieldAt K f a) :=
    fun a ha => LaneA.phaseField_lipschitz (F := fun u => vlasovForce K (f u)) (t := a) (hL a ha)
  have hz := LaneE.linBackward_flow_continuous hd hK2 hs hKb hr hw hf hT hsol hZ
  refine ⟨(hx i).continuousOn,hU.continuousOn,?_⟩
  refine (perturbed_flow hZ hv hz ⟨T,T.2,le_rfl⟩ (fun u => X u i) U hU.continuousOn ?_).2
  intro a ha
  have hp (b) (hb : b ∈ Icc (0:ℝ) T) : X b = hS.choose b := by
    have he : (clampT T b : ℝ) = b := congrArg Subtype.val (projIcc_of_mem T.2 hb)
    simp only [X,particlePath,dite_eq_left hS,he]
  have he : vlasovForce K (f a) (X a i).1 + U a = (newtonField K (X a) i).2 := by
    have he' : (clampT T a : ℝ) = a := congrArg Subtype.val (projIcc_of_mem T.2 ha)
    unfold U
    rw [he']
    abel
  rw [he,hp a ha]
  exact (hasDerivWithinAt_pi.mp (hS.choose_spec.1.2.2 a ha) i).congr
    (fun b hb => congrFun (hp b hb) i) (congrFun (hp a ha) i)

#print axioms pullback
#print axioms velocity_fderiv
end KineticRiesz.Pro.Tagged.Material
