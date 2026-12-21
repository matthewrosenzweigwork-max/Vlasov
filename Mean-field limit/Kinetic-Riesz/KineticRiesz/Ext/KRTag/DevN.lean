module
public import KineticRiesz.Ext.KRTag.Velocity
public import KineticRiesz.LaneE.FlowCont
public import KineticRiesz.Impl.LaneE.CriterionMeas
public import KineticRiesz.Frozen.Shared.newtonField

/-! The three components of the tagged deviation in the line 3472 anchor.
The same survival predicate is used before taking either coordinate. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
open KineticRiesz.Impl.LaneE.Criterion
  (measurable_particlePath survivesUniquelyOn_iff)

variable {d k m N : ℕ} {T : ℝ≥0} (K : Pos d → Pos d)
    {Zf : Icc (0:ℝ) T → Icc (0:ℝ) T → Phase d → Phase d}
    (hc : Continuous fun p : Icc (0:ℝ) T × Icc (0:ℝ) T × Phase d => Zf p.1 p.2.1 p.2.2)

def coordPath (hc : Continuous fun p : Icc (0:ℝ) T × Icc (0:ℝ) T × Phase d => Zf p.1 p.2.1 p.2.2)
    (θ : Phase d → Pos d) (hθ : Continuous θ) (Z : Config d N) (i : Fin N) :
    C(Icc (0:ℝ) T,Pos d) where
  toFun t := open Classical in
    if SurvivesUniquelyOn (newtonField K) T Z then
      Real.sqrt N • (θ (particlePath (newtonField K) T Z t i) -
        θ (Zf t ⟨0,le_rfl,T.2⟩ (Z i))) else 0
  continuous_toFun := by
    classical
    by_cases hs : SurvivesUniquelyOn (newtonField K) T Z
    · simp only [ite_eq_left hs, particlePath, dite_eq_left hs]
      have h := continuousOn_iff_continuous_domRestrict.mp (KineticRiesz.Impl.LaneE.Criterion.IsCFSolution.continuousOn hs.choose_spec.1)
      have hv : Continuous fun t => Zf t ⟨0,le_rfl,T.2⟩ (Z i) :=
        hc.comp (continuous_id.prodMk (continuous_const (y := ((⟨0,le_rfl,T.2⟩ : Icc (0:ℝ) T),Z i))))
      exact ((hθ.comp ((continuous_apply i).comp h)).sub (hθ.comp hv)).const_smul (Real.sqrt N)
    · simp only [ite_eq_right hs]
      exact continuous_const


theorem coordPath_measurable {s CK : ℝ} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (θ : Phase d → Pos d) (hθ : Continuous θ) (i : Fin N) :
    Measurable fun Z : Config d N => coordPath K hc θ hθ Z i := by
  classical
  obtain ⟨hS,hP⟩ := measurable_particlePath (N := N) ((N:ℝ)-1)⁻¹ hK2 hKb hs T.2
  have hu : MeasurableSet {Z : Config d N | SurvivesUniquelyOn (newtonField K) T Z} := by
    simp_rw [newtonField,survivesUniquelyOn_iff _ hK2 hKb hs]
    exact hS
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  have hv : Continuous fun Z : Config d N => Zf t ⟨0,le_rfl,T.2⟩ (Z i) :=
    hc.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_apply i)))
  have hp : Measurable fun Z : Config d N => particlePath (newtonField K) T Z t i :=
    (measurable_pi_apply i).comp (hP t)
  exact Measurable.ite hu (((hθ.measurable.comp hp).sub
    (hθ.comp hv).measurable).const_smul (Real.sqrt N)) measurable_const

def devN (k : ℕ) (tν : Fin m → ℝ) (n : ℕ) (Z : Config d (k+n)) (i : Fin k) : TagSpace d T m :=
  (coordPath K hc Prod.fst continuous_fst Z (Fin.castAdd n i),
    velRecord tν (coordPath K hc Prod.snd continuous_snd Z (Fin.castAdd n i)))

theorem devN_measurable {s CK : ℝ} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hKb : KernelBounds s CK K) (hs : 0 ≤ s)
    (k : ℕ) (tν : Fin m → ℝ) (n : ℕ) :
    Measurable (devN K hc k tν n) := by
  refine Measurable.of_eval fun i => ?_
  have hc' : Continuous (fun p : C(Icc (0:ℝ) T,Pos d) × C(Icc (0:ℝ) T,Pos d) =>
      ((p.1,velRecord tν p.2) : TagSpace d T m)) :=
    continuous_fst.prodMk ((velRecord_cont tν).comp continuous_snd)
  exact hc'.measurable.comp
    ((coordPath_measurable K hc hK2 hKb hs Prod.fst continuous_fst (Fin.castAdd n i)).prodMk
      (coordPath_measurable K hc hK2 hKb hs Prod.snd continuous_snd (Fin.castAdd n i)))

theorem devN_pos (tν : Fin m → ℝ) (n : ℕ) (Z : Config d (k+n)) (i : Fin k)
    (t : Icc (0:ℝ) T) :
    (devN K hc k tν n Z i).1 t =
      open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
        Real.sqrt (k+n : ℕ) • ((particlePath (newtonField K) T Z t (Fin.castAdd n i)).1 -
          (Zf t ⟨0,le_rfl,T.2⟩ (Z (Fin.castAdd n i))).1) else 0 := rfl

theorem devN_vel (tν : Fin m → ℝ) (n : ℕ) (Z : Config d (k+n)) (i : Fin k) :
    ((devN K hc k tν n Z i).2.1 : ℝ → Pos d) =ᵐ[volume.restrict (Icc (0:ℝ) T)]
      fun t => open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
        Real.sqrt (k+n : ℕ) •
          ((particlePath (newtonField K) T Z (clampT T t) (Fin.castAdd n i)).2 -
            (Zf (clampT T t) ⟨0,le_rfl,T.2⟩ (Z (Fin.castAdd n i))).2) else 0 :=
  velRecord_ae tν (coordPath K hc Prod.snd continuous_snd Z (Fin.castAdd n i))

theorem devN_obs (tν : Fin m → ℝ) (n : ℕ) (Z : Config d (k+n)) (i : Fin k) (ν : Fin m) :
    (devN K hc k tν n Z i).2.2 ν =
      open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
        Real.sqrt (k+n : ℕ) •
          ((particlePath (newtonField K) T Z (clampT T (tν ν)) (Fin.castAdd n i)).2 -
            (Zf (clampT T (tν ν)) ⟨0,le_rfl,T.2⟩ (Z (Fin.castAdd n i))).2) else 0 := rfl

#print axioms devN_measurable
#print axioms devN_pos
#print axioms devN_vel
#print axioms devN_obs
end KineticRiesz.Pro.Tagged
