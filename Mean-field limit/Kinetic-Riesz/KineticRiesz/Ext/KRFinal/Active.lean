module
public import KineticRiesz.Ext.KRFinal.Polar
public import KineticRiesz.Impl.LaneC.FailIII.CpPi
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology KineticRiesz.LaneG
  KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt
open scoped ENNReal
variable {d : ℕ}

def side (o : Bool) : ℝ := if o then 1 else -1
def tauLaw (o : Bool) : Measure ℝ :=
  (2 : ℝ≥0∞) • volume.restrict (Icc (side o - 1/4) (side o + 1/4))

theorem mp_tau (o : Bool) :
    MeasurePreserving (fun x => side o - x) shiftLaw (tauLaw o) := by
  have m := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (side o)).restrict_preimage
    (measurableSet_Icc (a := side o - 1/4) (b := side o + 1/4))
  rw [show (fun x => side o - x) ⁻¹' Icc (side o - 1/4) (side o + 1/4) = Icc (-(1/4)) (1/4) by
    ext x; simp only [mem_preimage,mem_Icc]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith] at m
  exact m.smul_measure (2 : ℝ≥0∞)

def coord (o : Bool) (q : Param d) : KRObs.Active d × Extra d :=
  ((turned o q.1.1, turned o q.1.2, (pick o q.2.1).1, side o - q.2.2), (pick o q.2.1).2)

def activeLaw (δ : FailData d) (j : ℕ) (o : Bool) : Measure (KRObs.Active d) :=
  (densLaw (restrDens δ.rC (radIn j δ.ρC))).prod
    ((densLaw (restrDens δ.rP (radIn j δ.ρP))).prod
      ((capLawPlus δ.π δ.g).prod (tauLaw o)))

theorem mp_radial (r : ℝ → ℝ) (R : ℝ) (o : Bool) :
    MeasurePreserving (turned (d := d) o) (densLaw (restrDens r R)) (densLaw (restrDens r R)) := by
  cases o
  · exact MeasurePreserving.id _
  refine ⟨(srcS d).continuous.measurable, ?_⟩
  have h := map_isometry_withDensity (srcS d) (fun x => ENNReal.ofReal (restrDens r R x))
  have e : ∀ x : Pos d, restrDens r R (srcS d x) = restrDens r R x := by
    intro x
    simp [restrDens, Set.indicator, Metric.mem_closedBall]
  simp only [e] at h
  exact h

theorem mp_shuffle {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (A : Measure α) (B : Measure β) (C : Measure γ) [SFinite A] [SFinite B] [SFinite C] :
    MeasurePreserving (fun x : (α × β) × γ => ((x.1.1,x.2),x.1.2))
      ((A.prod B).prod C) ((A.prod C).prod B) :=
  (measurePreserving_prodAssoc A C B).symm.comp
    (((MeasurePreserving.id A).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc A B C))

instance (o : Bool) : IsProbabilityMeasure (tauLaw o) := by
  rw [← (mp_tau o).map_eq]; infer_instance

theorem rem_prob {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ) :
    IsProbabilityMeasure (remLaw δ) := by
  obtain ⟨_,_,_,e,f,i,j,k,l⟩ := pair_data_facts hd hδ
  obtain ⟨hA,hD,hB⟩ := pairParamLaw_probs e f i j k l
  unfold remLaw
  infer_instance

theorem cap_prob {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ) :
    IsProbabilityMeasure (capLawPlus δ.π δ.g) := by
  obtain ⟨_,_,_,e,f,i,j,k,l⟩ := pair_data_facts hd hδ
  obtain ⟨hA,hD,hB⟩ := pairParamLaw_probs e f i j k l
  rw [← (mp_polar hd hδ).map_eq]; infer_instance

theorem coord_preserving {s : ℝ} {δ : FailData d} (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    (j : ℕ) (o : Bool) :
    MeasurePreserving (coord o) (params δ j) ((activeLaw δ j o).prod (remLaw δ)) := by
  have := rem_prob hd hδ
  have := cap_prob hd hδ
  obtain ⟨_,_,_,e,f,i,t,k,l⟩ := pair_data_facts hd hδ
  have := isProbabilityMeasure_pairParamLaw δ.π δ.ϑ δ.g e f i t k l
  let C : Measure (Pos d) := densLaw (restrDens δ.rC (radIn j δ.ρC))
  let P : Measure (Pos d) := densLaw (restrDens δ.rP (radIn j δ.ρP))
  let W := capLawPlus δ.π δ.g
  let T := tauLaw o
  let U := remLaw δ
  have hC : SFinite C := by unfold C densLaw; infer_instance
  have hP : SFinite P := by unfold P densLaw; infer_instance
  have h1 := (mp_shuffle W U T).comp ((mp_pick hd hδ o).prod (mp_tau o))
  have h2 := ((mp_radial (d := d) δ.rC (radIn j δ.ρC) o).prod
    (mp_radial (d := d) δ.rP (radIn j δ.ρP) o)).prod h1
  rw [params, cpLaw_eq_densLaw hδ j]
  exact ((measurePreserving_prodAssoc C P (W.prod T)).prod (MeasurePreserving.id U)).comp
    ((measurePreserving_prodAssoc (C.prod P) (W.prod T) U).symm.comp h2)

end KineticRiesz.Pro.Round
