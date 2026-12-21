module

public import KineticRiesz.LaneG.FailureKernel
public import KineticRiesz.Impl.LaneE.CriterionMeas
public import KineticRiesz.Frozen.LaneG.IsCFSolutionIcc
public import KineticRiesz.Frozen.Shared.odeField

/-!
# th:failure, sub-chain (ii): Liouville and measurability on `[-h,h]` (interface I2)

Source l.5998-6003 ("transported by the differential of a volume preserving map") and l.6333-6345
(change of variables on sections). Reuse (provenance): E's staged `exists_truncFlow`
(Impl/LaneE/CriterionFlow.lean l.116), `measurable_particlePath_of_flows`, `measurable_particlePath`,
`flow_eqOn_of_isCFSolution`, `particlePath_eq_of_isCFSolution` (Impl/LaneE/CriterionMeas.lean,
CriterionSurv.lean), same carrier `Config d N`, kernel `rieszForce s` (E's `KernelBounds` from our
`kernelBounds_rieszForce`). Backward times by time reversal `(x,v) ↦ (x,-v)`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Failure

open MeasureTheory Set Filter Topology KineticRiesz.LaneG KineticRiesz.Impl.LaneE.Criterion
open scoped NNReal

variable {d N : ℕ}

/-- Velocity reversal. -/
@[expose] def velRev (Z : Config d N) : Config d N := fun i => ((Z i).1, -(Z i).2)

theorem velRev_velRev (Z : Config d N) : velRev (velRev Z) = Z := by
  funext i; simp [velRev]

theorem continuous_velRev : Continuous (velRev (d := d) (N := N)) :=
  continuous_pi fun i => ((continuous_apply i).fst).prodMk ((continuous_apply i).snd.neg)

theorem measurePreserving_velRev :
    MeasurePreserving (velRev (d := d) (N := N)) volume volume := by
  have h1 : MeasurePreserving (fun z : Phase d => (z.1, -z.2)) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg (volume : Measure (Pos d)))
  exact measurePreserving_pi (fun _ : Fin N => (volume : Measure (Phase d)))
    (fun _ => (volume : Measure (Phase d))) fun _ => h1

theorem velRev_preimage (A : Set (Config d N)) : velRev ⁻¹' A = velRev '' A := by
  ext Z; constructor
  · intro h; exact ⟨velRev Z, h, velRev_velRev Z⟩
  · rintro ⟨W, hW, rfl⟩; simpa [mem_preimage, velRev_velRev] using hW

theorem pairField_velRev (c : ℝ) (K : Pos d → Pos d) (Y : Config d N) :
    pairField c K (velRev Y) = -(velRev (pairField c K Y)) := by
  funext i; simp [pairField, velRev]

theorem noCollision_velRev {Y : Config d N} (h : NoCollision Y) : NoCollision (velRev Y) := by
  simpa [NoCollision, velRev] using h

/-- Reversed solutions: if `y` solves forward on `[0,h]` from `velRev Z`, then
`t ↦ velRev (y (-t))` solves on `[-h,0]` and has value `Z` at `0`. -/
theorem hasDerivWithinAt_velRev_neg (c : ℝ) (K : Pos d → Pos d) {h : ℝ} {y : ℝ → Config d N}
    (hy : ∀ t ∈ Icc (0 : ℝ) h, HasDerivWithinAt y (pairField c K (y t)) (Icc 0 h) t)
    {t : ℝ} (ht : t ∈ Icc (-h) 0) :
    HasDerivWithinAt (fun u => velRev (y (-u))) (pairField c K (velRev (y (-t)))) (Icc (-h) 0) t := by
  have hmt : -t ∈ Icc (0 : ℝ) h := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hneg : HasDerivWithinAt (fun u : ℝ => -u) (-1) (Icc (-h) 0) t := (hasDerivAt_neg t).hasDerivWithinAt
  have hmaps : MapsTo (fun u : ℝ => -u) (Icc (-h) 0) (Icc 0 h) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hc := (hy (-t) hmt).scomp t hneg hmaps
  have hL : HasFDerivAt (velRev (d := d) (N := N))
      (ContinuousLinearMap.pi fun i => ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.proj i)).prod (-((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.proj i)))) (y (-t)) := by
    have : (velRev (d := d) (N := N)) = ⇑(ContinuousLinearMap.pi fun i => ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.proj i)).prod (-((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.proj (R := ℝ) i)))) := by
      funext Z i; simp [velRev]
    rw [this]; exact ContinuousLinearMap.hasFDerivAt _
  have hcomp := hL.comp_hasDerivWithinAt t hc
  convert hcomp using 1
  · rfl
  · rw [pairField_velRev]
    funext i
    refine Prod.ext ?_ ?_ <;> simp [velRev]

/-- Forward and reversed forward solutions from a two-sided one. -/
theorem isCFSolution_of_Icc (c : ℝ) (K : Pos d → Pos d) {h : ℝ} (hh : 0 ≤ h) {Z : Config d N}
    {x : ℝ → Config d N} (hx : IsCFSolutionIcc (pairField c K) (-h) h Z x) :
    IsCFSolution (pairField c K) h Z x ∧
      IsCFSolution (pairField c K) h (velRev Z) (fun u => velRev (x (-u))) := by
  obtain ⟨hx0, hxc, hxd⟩ := hx
  have hsub : Icc (0 : ℝ) h ⊆ Icc (-h) h := Icc_subset_Icc (by linarith) le_rfl
  refine ⟨⟨hx0, fun t ht => hxc t (hsub ht), fun t ht => (hxd t (hsub ht)).mono hsub⟩,
    ⟨by simp [hx0], fun t ht => noCollision_velRev
      (hxc (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩), fun t ht => ?_⟩⟩
  have hmt : -t ∈ Icc (-h) h := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hneg : HasDerivWithinAt (fun u : ℝ => -u) (-1) (Icc 0 h) t := (hasDerivAt_neg t).hasDerivWithinAt
  have hmaps : MapsTo (fun u : ℝ => -u) (Icc 0 h) (Icc (-h) h) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hc := (hxd (-t) hmt).scomp t hneg hmaps
  have hL : HasFDerivAt (velRev (d := d) (N := N))
      (ContinuousLinearMap.pi fun i => ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.proj i)).prod (-((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.proj i)))) (x (-t)) := by
    have : (velRev (d := d) (N := N)) = ⇑(ContinuousLinearMap.pi fun i => ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.proj i)).prod (-((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
        (ContinuousLinearMap.proj (R := ℝ) i)))) := by
      funext Z i; simp [velRev]
    rw [this]; exact ContinuousLinearMap.hasFDerivAt _
  have hcomp := hL.comp_hasDerivWithinAt t hc
  convert hcomp using 1
  · rfl
  · rw [pairField_velRev]
    funext i
    refine Prod.ext ?_ ?_ <;> simp [velRev]

/-- Two-sided solvability is forward solvability from `Z` and from `velRev Z`. -/
theorem exists_isCFSolutionIcc_iff (c : ℝ) (K : Pos d → Pos d) {h : ℝ} (hh : 0 ≤ h)
    (Z : Config d N) :
    (∃ x, IsCFSolutionIcc (pairField c K) (-h) h Z x) ↔
      SurvivesOn (pairField c K) h Z ∧ SurvivesOn (pairField c K) h (velRev Z) := by
  constructor
  · rintro ⟨x, hx⟩
    have H := isCFSolution_of_Icc c K hh hx
    exact ⟨⟨x, H.1⟩, ⟨_, H.2⟩⟩
  · rintro ⟨⟨z, hz0, hzc, hzd⟩, ⟨y, hy0, hyc, hyd⟩⟩
    set x : ℝ → Config d N := fun t => if 0 ≤ t then z t else velRev (y (-t)) with hxdef
    have hx0 : x 0 = Z := by simp [hxdef, hz0]
    have hneg0 : velRev (y (-0)) = Z := by simp [hy0, velRev_velRev]
    refine ⟨x, hx0, fun t ht => ?_, fun t ht => ?_⟩
    · by_cases h0 : 0 ≤ t
      · simp only [hxdef, h0, ↓reduceIte]; exact hzc t ⟨h0, ht.2⟩
      · simp only [hxdef, h0, ↓reduceIte]
        exact noCollision_velRev (hyc (-t) ⟨by linarith, by linarith [ht.1]⟩)
    · have hunion : Icc (-h) h = Icc (-h) 0 ∪ Icc 0 h := (Icc_union_Icc_eq_Icc (by linarith) hh).symm
      rw [hunion]
      have hR : HasDerivWithinAt x (pairField c K (x t)) (Icc 0 h) t := by
        by_cases h0 : 0 ≤ t
        · have hxt : x t = z t := by simp [hxdef, h0]
          rw [hxt]
          exact (hzd t ⟨h0, ht.2⟩).congr (fun u hu => by simp [hxdef, hu.1]) hxt
        · have : t ∉ closure (Icc (0 : ℝ) h) := by rw [closure_Icc]; exact fun hm => h0 hm.1
          exact HasFDerivWithinAt.of_notMem_closure this
      have hL : HasDerivWithinAt x (pairField c K (x t)) (Icc (-h) 0) t := by
        by_cases h0 : t ≤ 0
        · have hxt : x t = velRev (y (-t)) := by
            by_cases ht0 : 0 ≤ t
            · have : t = 0 := le_antisymm h0 ht0
              subst this; simp [hxdef, hz0, hy0, velRev_velRev]
            · simp [hxdef, ht0]
          rw [hxt]
          refine (hasDerivWithinAt_velRev_neg c K hyd ⟨ht.1, h0⟩).congr (fun u hu => ?_) hxt
          by_cases hu0 : 0 ≤ u
          · have : u = 0 := le_antisymm hu.2 hu0
            subst this; simp [hxdef, hz0, hy0, velRev_velRev]
          · simp [hxdef, hu0]
        · have : t ∉ closure (Icc (-h) (0 : ℝ)) := by rw [closure_Icc]; exact fun hm => h0 hm.2
          exact HasFDerivWithinAt.of_notMem_closure this
      exact hL.union hR

end KineticRiesz.Impl.LaneG.Failure
