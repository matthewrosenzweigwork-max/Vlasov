module
public import KineticRiesz.Ext.KRRec.Close
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round
open InformationTheory ProbabilityTheory Real
variable {a b η R r : ℝ} {D : FailData d}
variable {B K F L U V : ℝ} {Q : Fin n → Param d} {W : Fin n → ℝ → Config d 2}
    {x : ℝ → Config d (2*n)}
    {X : (Fin n → Param d) → Config d (2*n)}
    {j : ℕ}


variable {u W₀ : ℝ} {E : ℕ → ℕ → ℝ}
    {Y : ℕ → (n : ℕ) → (Fin n → Param d) → Config d (2*n)}
    {P : ℕ → (n : ℕ) → Measure (Config d (2*n))}

lemma Setup.near (T : Setup D s lam a b c η u E V W₀ R r K U Y) {M : ℝ≥0∞}
    (hb : ∀ j h i t, (params D j).map (fun q => broken h q i t) ≤ M • volume) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      NearData (stepH a (2*n)) (r/2) R M (raw D s lam a b c u E V W₀ Y j n) := by
  filter_upwards [T.insert,T.hm,T.hx] with j hp hm hx
  filter_upwards [hp,hm,hx,T.ht,eventual_cost T.H lam R r U K] with n hi hm' hx' ht hres
  let A := event D j a b c u (E j) V W₀ n
  let μ := (iid D j n)[|A]
  let h := stepH a (2*n)
  let Φ := fun t => (exactFlowAt (odeField s lam) (-h) h t : Config d (2*n) → Config d (2*n))
  let F := Φ (-h) ∘ (Y j n)
  let G := (phaseMap (srcS d) ∘ Φ h) ∘ (Y j n)
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨T.H.hs,T.H.hsd⟩
  have h1 : -h ∈ Icc (-h) h := left_mem_Icc.mpr (neg_le_self ht.hh.le)
  have h2 : h ∈ Icc (-h) h := right_mem_Icc.mpr (neg_le_self ht.hh.le)
  have hM := measurable_exactFlowAt (N:=2*n) hs' T.hlam ht.hh.le h1
  have hP := (measurable_phaseMap' (N:=2*n) (srcS d)).comp
    (measurable_exactFlowAt hs' T.hlam ht.hh.le h2)
  have hA : MeasurableSet A := event_meas T.H.hd T.hD _ _
  have hπ := params_prob T.H.hd T.hD j
  have : IsProbabilityMeasure (iid D j n) := by unfold iid; infer_instance
  have hprob : IsProbabilityMeasure μ := cond_isProbabilityMeasure
    ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (mass_ge T.H.hd T.hD hi)).ne'

  have he : ∀ᵐ w ∂μ, EndpointClose h (-h) (r/2) (sepB c (2*n)) R w (F w) ∧
      EndpointClose h h (r/2) (sepB c (2*n)) R w (G w) := by
    unfold μ ProbabilityTheory.cond
    apply Measure.ae_smul_measure
    apply (ae_restrict_iff' hA).2
    filter_upwards [hx'] with w hw hw'
    obtain ⟨_,W,x,hq,hz,he⟩ := hw hw'
    have hsx : IsCFSolutionIcc (odeField s lam) (-h) h (Y j n w) x := he.symm ▸ hz.hsol
    simp only [F,G,Φ,Function.comp_apply]
    rw [exactFlowAt_eq_of_icc T.H.hs.le ht.hh.le hsx h1,
      exactFlowAt_eq_of_icc T.H.hs.le ht.hh.le hsx h2]
    refine ⟨close_motion ht hq hz hres ?_,close_reflect (close_motion ht hq hz hres ?_)⟩
    · exact (abs_neg h).trans (abs_of_pos ht.hh)
    · exact abs_of_pos ht.hh
  refine ⟨μ,params D j,F,G,sepB c (2*n),?_,hprob,hπ,(hM.comp hm').aemeasurable,
    (hP.comp hm').aemeasurable,ht.hB,pair_delete (good_meas T.H.hd T.hD _ _ _ _ _ _ _) hi le_rfl,
    fun t i => hb j h i t,he.mono (fun _ h => h.1),he.mono (fun _ h => h.2)⟩
  unfold raw
  rw [roundLawGen_eq,mixed,endpoints,Measure.map_map hM hm',Measure.map_map hP hm']

end KineticRiesz.Pro.Round.Recovery
