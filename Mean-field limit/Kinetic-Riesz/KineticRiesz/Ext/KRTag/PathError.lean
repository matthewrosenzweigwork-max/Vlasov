module
public import KineticRiesz.Ext.KRTag.Coefficient
public import KineticRiesz.Ext.KRTag.Impulse
public import KineticRiesz.LaneE.ProdLaw
public import KineticRiesz.Impl.LaneE.CriterionSymm
public import KineticRiesz.LaneE.FlowCont
public import KineticRiesz.Impl.LaneE.CriterionPathErr
public import KineticRiesz.Impl.LaneA.ForceC1

/-! Coordinate path measurability and identification of the reference flow. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d : ℕ} {T : ℝ≥0} {K : Pos d → Pos d} {f : ℝ → Phase d → ℝ}
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneE.Criterion
  (measurable_particlePath force_bounds pairField_equivariant particlePath_comp_perm)

theorem tag_flow_eq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf) (t : Icc (0:ℝ) T) (z : Phase d) :
    Zf t ⟨0,le_rfl,T.2⟩ z = Φ t z := by
  let t0 : Icc (0:ℝ) T := ⟨0,le_rfl,T.2⟩
  obtain ⟨C,hC⟩ := force_bounds hd hs hK2 hKb hr hw T.2 hsol
  let V : ℝ → Phase d → Phase d := fun u p => (p.2,vlasovForce K (f u) p.1)
  have hL : ∀ u ∈ Icc (0:ℝ) T, LipschitzWith (max 1 C) (V u) :=
    fun u hu => KineticRiesz.LaneA.phaseField_lipschitz (F := fun u => vlasovForce K (f u))
      (hC u hu).2
  let X : ℝ → Phase d := fun r => Zf (clampT T r) t0 z
  have hX : ∀ r ∈ Icc (0:ℝ) T, HasDerivWithinAt X (V r (X r)) (Icc 0 T) r := by
    intro r hr
    rw [show X r = Zf ⟨r,hr⟩ t0 z from congrArg (fun b => Zf b t0 z) (projIcc_of_mem T.2 hr)]
    exact (hZ t0 z).2 ⟨r,hr⟩
  have h0 : X 0 = Φ 0 z := by
    unfold X
    rw [show clampT T 0 = t0 from projIcc_val T.2 t0,(hZ t0 z).1,hsol.flow_zero]
  have h := KineticRiesz.Impl.LaneB.Vacuum.Glaeser.ode_eqOn hL hX
    (g := fun r => Φ r z) (hsol.flow_ode z) t0.2 h0 t.2
  change Zf (clampT T t) t0 z = _ at h
  rwa [show clampT T t = t from projIcc_val T.2 t] at h

def phaseErr (K : Pos d → Pos d) (Φ : ℝ → Phase d → Phase d) (T : ℝ≥0)
    (N : ℕ) (i : Fin N) (Z : Config d N) :=
  ⨆ t : Icc (0:ℝ) T, edist (particlePath (newtonField K) T Z t i) (Φ t (Z i))

lemma phaseErr_measurable {s CK : ℝ} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    {w f₀ : Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (N : ℕ) (i : Fin N) : Measurable (phaseErr K Φ T N i) := by
  classical
  let X (Z : Config d N) : C(Icc (0:ℝ) T, Phase d) := {
    toFun := fun t => particlePath (newtonField K) T Z t i
    continuous_toFun := by
      by_cases h : SurvivesUniquelyOn (newtonField K) T Z
      · simp only [particlePath,dite_eq_left h]
        exact (continuous_apply i).comp (continuousOn_iff_continuous_domRestrict.mp
          (KineticRiesz.Impl.LaneE.Criterion.IsCFSolution.continuousOn h.choose_spec.1))
      · simp only [particlePath,dite_eq_right h]
        exact continuous_const
  }
  let Y (Z : Config d N) : C(Icc (0:ℝ) T, Phase d) :=
    ⟨fun t => Φ t (Z i),continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn (fun r => Φ r (Z i)) (Icc (0:ℝ) T) from
        fun r hr => (hsol.flow_ode (Z i) r hr).continuousWithinAt)⟩
  have hX : Measurable X := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    exact (measurable_pi_apply i).comp ((measurable_particlePath (N := N)
      ((N:ℝ)-1)⁻¹ hK2 hKb hs T.2).2 t)
  have hY : Measurable Y := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    exact (hsol.flow_continuous t t.2).measurable.comp (measurable_pi_apply i)
  have he : phaseErr K Φ T N i = (fun Z => edist (X Z) (Y Z)) :=
    funext fun Z => (ContinuousMap.edist_eq_iSup (f := X Z) (g := Y Z)).symm
  rw [he]
  exact hX.edist hY

lemma phaseErr_perm (K : Pos d → Pos d) (Φ : ℝ → Phase d → Phase d) (T : ℝ≥0)
    (N : ℕ) (i : Fin N) (Z : Config d N) (σ : Equiv.Perm (Fin N)) :
    phaseErr K Φ T N i (Z ∘ σ) = phaseErr K Φ T N (σ i) Z := by
  have hF : ∀ Z : Config d N, ∀ σ : Equiv.Perm (Fin N),
      newtonField K (Z ∘ σ) = newtonField K Z ∘ σ := pairField_equivariant ((N:ℝ)-1)⁻¹ K
  simp only [phaseErr,particlePath_comp_perm hF,Function.comp_apply]

#print axioms tag_flow_eq
#print axioms phaseErr_measurable
end KineticRiesz.Pro.Tagged
