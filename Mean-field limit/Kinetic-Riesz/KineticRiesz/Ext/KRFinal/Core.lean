module
public import KineticRiesz.Ext.KRLaw.Core
public import KineticRiesz.LaneG.FailurePairData
public import KineticRiesz.Ext.KRFinal.Array
public import KineticRiesz.Impl.LaneC.FailIII.CpPi
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}

theorem core_compact (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s ∧ s < d) (j : ℕ) :
    IsCompact (core (pairBundle d hd s) j) := by
  let δ := pairBundle d hd s
  have hδ := isFailData_pairBundle hd (Or.inl hs)
  have hg : 0 < 1/((j:ℝ)+2) := by positivity
  have hC : IsCompact (centerCut δ (j-1)) := by
    simpa [closedBall] using!
      (isCompact_closedBall (0 : Pos d) (radIn (j-1) δ.ρC)).prod
        (isCompact_closedBall (0 : Pos d) (radIn (j-1) δ.ρP))
  have hT : IsCompact (shiftCut j) := by
    simpa [shiftCut,closedBall,Real.norm_eq_abs,Real.dist_eq] using
      isCompact_closedBall (0 : ℝ) (1/4 - 1/((j:ℝ)+8))
  refine hC.prod (IsCompact.prod ?_ hT)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hpair,_⟩ := hδ
  obtain ⟨hπ,_,_,_,_,hϑ,_,_,_,ε,hcap⟩ := hpair hd
  obtain ⟨_,_,_,hgs,_⟩ := hcap
  have hm : Continuous δ.π := hπ.continuous
  have hn : Continuous δ.ϑ := hϑ.continuous
  have hl : Continuous δ.g := hgs.continuous
  have hp : ∀ t, 1/((j:ℝ)+2) ≤ δ.π t → t ∈ closedBall (1:ℝ) kap :=
    fun _ h => tsupport_nbumpE_subset volume (1 : ℝ) kap_pos.le
      (subset_tsupport _ (hg.trans_le h).ne')
  have hu : ∀ t, 1/((j:ℝ)+2) ≤ δ.ϑ t → t ∈ closedBall (0:ℝ) kap :=
    fun _ h => tsupport_nbumpE_subset volume (0 : ℝ) kap_pos.le
      (subset_tsupport _ (hg.trans_le h).ne')
  apply ((isCompact_closedBall (1 : ℝ) kap).prod ((isCompact_sphere (0 : Pos d) 1).prod
    ((isCompact_sphere (0 : Pos d) 1).prod (isCompact_closedBall (0:ℝ) kap)))).of_isClosed_subset
  · have eq : pairCut δ j =
        {q : ℝ × Pos d × Pos d × ℝ | 1/((j:ℝ)+2) ≤ δ.π q.1 ∧
        ‖q.2.1‖ = 1 ∧ 1/((j:ℝ)+2) ≤ δ.g q.2.1 ∧
        ‖srcS d q.2.2.1‖ = 1 ∧ 1/((j:ℝ)+2) ≤ δ.g (srcS d q.2.2.1) ∧
        1/((j:ℝ)+2) ≤ δ.ϑ q.2.2.2} := by
      ext q
      refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
      have ht := hp _ h.1
      rw [mem_closedBall,Real.dist_eq,abs_le,kap] at ht
      linarith
    rw [eq]
    simp only [Set.ofPred_and]
    repeat' apply IsClosed.inter
    all_goals first | apply isClosed_le | apply isClosed_eq
    all_goals fun_prop
  · rintro q ⟨_,hq,ha,_,hb,_,hc⟩
    exact ⟨hp _ hq,by simpa using ha,by simpa using hb,hu _ hc⟩

def window (δ : FailData d) (j : ℕ) (o : Bool) := (fun q => (coord o q).1) '' core δ j

theorem continuous_coord (o : Bool) : Continuous (coord (d := d) o) := by
  unfold coord pick turned
  cases o <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
end KineticRiesz.Pro.Round
