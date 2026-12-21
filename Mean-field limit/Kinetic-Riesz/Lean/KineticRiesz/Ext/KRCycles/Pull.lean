module
public import KineticRiesz.Ext.KRCycles.Eventual
public import KineticRiesz.Ext.KRFinal.Core
public import KineticRiesz.Ext.KRObs.Product
public import KineticRiesz.Impl.LaneG.FailEntLower
set_option autoImplicit false
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.LaneH
open KineticRiesz.Impl.LaneG KineticRiesz.Impl.LaneG.Failure KineticRiesz.Pro.Round
open KineticRiesz.Impl.LaneG.Round
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal
variable {d n : ℕ} {δ : FailData d} {s : ℝ}

abbrev Joined (d n : ℕ) := (Fin n → KRObs.Active d) × (Fin n → Extra d)

@[expose] def back (o : Bool) (q : Joined d n) : Fin n → Param d :=
  fun i => decode o (q.1 i) (q.2 i)

theorem back_coords (o : Bool) {j : ℕ} {q : Fin n → Param d}
    (h : ∀ i, q i ∈ core δ j) : back o (coords o q) = q := by
  funext i
  have hi := (h i).2.1
  refine decode_coord o (q i) hi.1 hi.2.2.1 ?_
  simpa using hi.2.2.2.2.1

theorem measurable_back (o : Bool) : Measurable (back (d := d) (n := n) o) := by
  unfold back
  cases o <;> simp only [decode, turned, Bool.false_eq_true, ↓reduceIte]
  all_goals fun_prop

theorem measurable_image (hd : 2 ≤ d) (hδ : IsFailData d s δ) (j : ℕ) (o : Bool)
    {E : Set (Fin n → Param d)} (hE : MeasurableSet E)
    (he : ∀ q ∈ E, ∀ i, q i ∈ core δ j) :
    MeasurableSet (coords o '' E) := by
  have eq : coords o '' E = back o ⁻¹' E ∩ {y | coords o (back o y) = y} := by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa only [mem_inter_iff,mem_preimage,mem_ofPred_eq,back_coords o (he q hq),and_true] using hq
    exact fun h => ⟨back o y,h.1,h.2⟩
  rw [eq]
  have m := (coords_preserving hd hδ j n o).measurable
  refine (measurable_back _ hE).inter ?_
  have hd' : MeasurableSet {y : Joined d n | dist (coords o (back o y)) y = 0} :=
    measurableSet_eq_fun ((m.comp (measurable_back _)).dist measurable_id) measurable_const
  simpa only [dist_eq_zero] using hd'

@[expose] def endpoint (s lam α : ℝ) (o : Bool) (x : Config d (2*n)) : Config d (2*n) :=
  let h := stepH α (2*n)
  let F := exactFlowAt (odeField s lam) (-h) h
  if o then FailEnt.phaseMap (srcS d) (F h x) else F (-h) x

theorem endpoint_meas {lam : ℝ} (α : ℝ) (hs : 0 < s ∧ s < d) (hl : 0 < lam) (o : Bool) :
    Measurable (endpoint (d := d) (n := n) s lam α o) := by
  have hh : 0 ≤ stepH α (2*n) := by unfold stepH; positivity
  cases o
  · exact FailEnt.measurable_exactFlowAt (Or.inl hs) hl hh ⟨le_rfl, by linarith⟩
  exact (FailEnt.measurable_phaseMap' _).comp
    (FailEnt.measurable_exactFlowAt (Or.inl hs) hl hh ⟨by linarith, le_rfl⟩)

theorem endpoint_map (lam α : ℝ) (o : Bool) (μ : Measure (Config d (2*n))) :
    endpointLaw s lam α μ o = μ.map (endpoint s lam α o) := by
  cases o <;> rfl

end KRCycles
end
